import Target

open Finset

private abbrev Direction := Fin 3
private abbrev Vertex := Finset Direction

private def signs (v : Vertex) : Direction → ℤ :=
  if v = {0} then ![0, 1, -1]
  else if v = {1} then ![-1, 0, 1]
  else if v = {2} then ![1, -1, 0]
  else if v = {0, 1} then ![-1, 1, 0]
  else if v = {0, 2} then ![1, 0, -1]
  else if v = {1, 2} then ![0, -1, 1]
  else ![0, 0, 0]

private theorem signs_cancel (v : Vertex) : (∑ k, signs v k) = 0 := by
  revert v
  decide +kernel

private theorem signs_match (v : Vertex) (k : Direction) :
    signs (symmDiff v {k}) k = signs v k := by
  revert v k
  decide +kernel

private theorem supported_edge (v : Vertex) (k : Direction) :
    signs v k ≠ 0 →
    ((symmDiff v {k}).card = 1 ∧ v.card = 2) ∨ ((symmDiff v {k}).card = 2 ∧ v.card = 1) := by
  revert v k
  decide +kernel

private noncomputable def phase (m : ℕ) : ℂ :=
  Complex.exp (-(Complex.ofReal (Real.pi * (m : ℝ) / 3)) * Complex.I)

private theorem phase_product : phase 2 * phase 1 = -1 := by
  rw [phase, phase, ← Complex.exp_add]
  have eq : -(Complex.ofReal (Real.pi * (2 : ℕ) / 3)) * Complex.I +
      -(Complex.ofReal (Real.pi * (1 : ℕ) / 3)) * Complex.I =
      -(↑Real.pi * Complex.I) := by
    push_cast
    ring
  rw [eq, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private noncomputable def scale (v : Vertex) : ℂ :=
  if v.card = 2 then Complex.I * phase 1 else 1

private noncomputable def amplitude (v : Vertex) (k : Direction) : ℂ :=
  scale v * (signs v k : ℂ)

private theorem amplitude_sum (v : Vertex) : (∑ k, amplitude v k) = 0 := by
  unfold amplitude
  rw [← mul_sum]
  norm_cast
  rw [signs_cancel, Int.cast_zero, mul_zero]

private theorem phase_edge (v : Vertex) (k : Direction) :
    phase (symmDiff v {k}).card *
      ((2 / (3 : ℂ)) * (∑ j, amplitude (symmDiff v {k}) j) -
        amplitude (symmDiff v {k}) k) = Complex.I * amplitude v k := by
  rw [amplitude_sum, mul_zero, zero_sub, amplitude, amplitude, signs_match]
  by_cases hz : signs v k = 0
  · simp [hz]
  rcases supported_edge v k hz with ⟨hp,hv⟩ | ⟨hp,hv⟩
  · simp only [scale, hp, hv, (show (1 : ℕ) ≠ 2 by decide), ite_false, ite_true, one_mul]
    rw [← mul_assoc, ← mul_assoc, Complex.I_mul_I]
    ring
  · simp only [scale, hp, hv, (show (1 : ℕ) ≠ 2 by decide), ite_false, ite_true, one_mul]
    calc
      _ = -(Complex.I * (phase 2 * phase 1) * ↑(signs v k)) := by ring
      _ = _ := by rw [phase_product]; ring

private theorem singleton_value : amplitude ({0} : Vertex) 1 = 1 := by
  have hs : signs ({0} : Vertex) (1 : Direction) = 1 := by decide +kernel
  simp [amplitude, scale, hs]

private theorem empty_value (k : Direction) : amplitude (∅ : Vertex) k = 0 := by
  have h : ∀ k : Direction, signs (∅ : Vertex) k = 0 := by decide +kernel
  simp [amplitude, h]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hnz : amplitude ≠ 0 := by
    intro he
    have hx := congrFun (congrFun he ({0} : Vertex)) (1 : Direction)
    rw [singleton_value] at hx
    norm_num at hx
  have eigen := h 3 (by decide) (fun _ => 1) (fun _ => Or.inl rfl)
    Complex.I amplitude hnz (fun v k => by
      simpa only [mul_one, Nat.cast_ofNat, phase] using phase_edge v k)
  have upper : (∑ k, ‖amplitude (∅ : Vertex) k‖ ^ 2) = 0 := by
    simp [empty_value]
  have lower : 1 ≤ ∑ k, ‖amplitude ({0} : Vertex) k‖ ^ 2 := by
    have hterm := single_le_sum (s := (univ : Finset Direction))
      (f := fun k => ‖amplitude ({0} : Vertex) k‖ ^ 2)
      (fun k _ => sq_nonneg _) (mem_univ (1 : Direction))
    simpa [singleton_value] using hterm
  rw [eigen {0} ∅, upper] at lower
  norm_num at lower
