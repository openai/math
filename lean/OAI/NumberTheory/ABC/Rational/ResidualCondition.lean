module

public import OAI.NumberTheory.ABC.Rational.Form
public import OAI.NumberTheory.ABC.Witt.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.ABC.Witt

/-- Evaluate an integer polynomial at `U = Z₀^P`, with
`Z₀` the tuple of base slots of the Witt variables. -/
def evalU (p s : ℕ) [NeZero s] {σ : Type} :
    MvPolynomial σ ℤ →+* WP σ s (ZMod p) :=
  eval₂Hom (Int.castRingHom _) fun j => X (j, 0) ^ (p ^ (s - 1))

/-- There is a common polynomial nonvanishing at the target, and,
for each direction `ℓ`, a polynomial representative
`Φ_ℓ = (∏ e, g_{ℓe}(U)^b_e) * R`
of its jets, with controlled degrees on the residual `R`.

Here `z` is the list of integer digit points, indexing the jets.
`p^(s-1)` is called `P` and `T * P` is `D`.
-/
def HasResidual (p s : ℕ) [Fact p.Prime] [NeZero s] {σ ι : Type} {E : ℕ}
    (F : Form σ E) (ε ρ : ℝ) (T : ℕ) (z : ι → σ → ℤ) (iStar : ι) : Prop :=
  let P := (p : ℝ) ^ (s - 1)
  let zw (i : ι) (j : σ) : W p s (ZMod p) := z i j
  ∃ Φ : WP σ s (ZMod p), waeval (zw iStar) Φ ≠ 0 ∧
    ∀ ℓ : Fin 3, ∃ R : WP σ s (ZMod p),
      Deg (wt p) ((F.mu ε ℓ * T - ∑ e, (quota ε T e : ℝ) * F.n ℓ e) * P) R ∧
      Deg (energy p) (((s : ℝ) - 1) * (T * P)) R ∧
      ∀ i, Jet (zw i) (ρ * (T * P))
        Φ ((∏ e, evalU p s (F.g ℓ e) ^ quota ε T e) * R)

end OAI.NumberTheory.ABC.Rational
