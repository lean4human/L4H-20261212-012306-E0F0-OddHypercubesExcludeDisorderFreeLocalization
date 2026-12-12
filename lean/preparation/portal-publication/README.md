# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is disorder-free localization absent on odd-dimensional hypercubes?

## Original statement

    For the spin-coupled Grover walk with the distance-dependent coupling below, is disorder-free localization absent in every positive odd dimension?
    
    By Wang's spectral criterion, this asks whether for every positive odd dimension $d$, every spin configuration $s$, every eigenvalue $\lambda$ of $W_s$, and every nonzero state $u$ satisfying $W_su=\lambda u$, the position weights satisfy
    $$
    \sum_{k\in D}|u(x,k)|^2=\sum_{k\in D}|u(y,k)|^2
    \qquad\text{for all }x,y\in V.
    $$
    Prove the assertion or give a counterexample.

## Source or original work

    Ce Wang, Spectral Criterion for Disorder-Free Localization of Quantum Walks on Hypercube: QBN Approach. First arXiv version, September 2026. Section Five, page fifteen, paragraph on the questions that remain open.

## Definitions and assumptions

    Let $D=\{0,\ldots,d-1\}$ be the coin directions and $V=\mathcal{P}(D)$ the set of vertices. A spin configuration assigns a sign $s_x\in\{-1,1\}$ to each vertex $x\in V$. A position and coin state is a complex amplitude function $u:V\times D\to\mathbb{C}$. The coupling angle at $x$ is $\phi_x=\pi|x|/d$. Write $\triangle$ for symmetric difference. The reduced Grover step acts by
    $$
    (W_su)(x,k)
    = \exp\!\left(-i\,\frac{\pi |x\triangle\{k\}|}{d}\,s_{x\triangle\{k\}}\right)
       \left(\frac{2}{d}\sum_{j\in D}u(x\triangle\{k\},j)-u(x\triangle\{k\},k)\right).
    $$
