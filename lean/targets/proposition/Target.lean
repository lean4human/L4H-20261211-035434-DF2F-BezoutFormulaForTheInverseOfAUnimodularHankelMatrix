import Mathlib

/-- The linear functional $\mathcal L(x^v)=g_v$ applied to $p(x)x^v$:
$\mathcal L(p\,x^v)=\sum_i p_i g_{i+v}$ (note.tex, §2). The sum is over all
coefficients of `p` (its support). -/
noncomputable def momentL {R : Type} [CommRing R] (g : ℕ → R) (p : Polynomial R) (v : ℕ) : R :=
  p.sum fun i a => a * g (i + v)

def wishpool_target_prop : Prop :=
  ∀ (R : Type) [CommRing R] (N : ℕ) (g : ℕ → R) (c d : Polynomial R),
    -- $H=(g_{i+k})_{i,k<N}$ has determinant 1
    (Matrix.of fun i k : Fin N => g ((i : ℕ) + (k : ℕ))).det = 1 →
    -- $c$ monic of degree $N$, $\deg d < N$
    c.Monic → c.natDegree = N → d.degree < (N : WithBot ℕ) →
    -- (orth): $\mathcal L(cx^v)=0$ and $\mathcal L(dx^v)=-\mathbf 1_{v=N-1}$ for $v<N$
    (∀ v : ℕ, v < N → momentL g c v = 0) →
    (∀ v : ℕ, v < N → momentL g d v = if v = N - 1 then -1 else 0) →
    ∀ i k : Fin N,
      (Matrix.of fun i k : Fin N => g ((i : ℕ) + (k : ℕ)))⁻¹ i k =
        -∑ v ∈ Finset.range ((k : ℕ) + 1),
          (c.coeff ((i : ℕ) + (k : ℕ) + 1 - v) * d.coeff v -
            d.coeff ((i : ℕ) + (k : ℕ) + 1 - v) * c.coeff v)
