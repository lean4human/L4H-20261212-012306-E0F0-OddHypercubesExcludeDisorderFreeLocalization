import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ), Odd d →
    ∀ (spin : Finset (Fin d) → ℂ),
      (∀ vertex, spin vertex = 1 ∨ spin vertex = -1) →
      ∀ (eigenvalue : ℂ) (amplitude : Finset (Fin d) → Fin d → ℂ),
        amplitude ≠ 0 →
        (∀ (vertex : Finset (Fin d)) (direction : Fin d),
          let predecessor := symmDiff vertex {direction}
          Complex.exp
              (-(Complex.ofReal (Real.pi * (predecessor.card : ℝ) / (d : ℝ))) *
                Complex.I * spin predecessor) *
              ((2 / (d : ℂ)) * Finset.sum Finset.univ (fun j : Fin d => amplitude predecessor j) -
                amplitude predecessor direction) =
            eigenvalue * amplitude vertex direction) →
        ∀ (left right : Finset (Fin d)),
          Finset.sum Finset.univ (fun k : Fin d => ‖amplitude left k‖ ^ 2) =
            Finset.sum Finset.univ (fun k : Fin d => ‖amplitude right k‖ ^ 2)
