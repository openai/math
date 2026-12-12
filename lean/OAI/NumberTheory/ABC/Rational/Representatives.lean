module

public import OAI.NumberTheory.ABC.Rational.ResidualLemma
public import OAI.NumberTheory.ABC.Residual.Formal

/-!
# Witnesses for `HasResidual`

In each direction, take the formal residual and substitute according to
the digit polynomials. This is the construction used in proving
`ResidualLemma`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Representatives

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count Residual MvPolynomial

variable {σ : Type} {E : ℕ}

/-- Slot expansion of a digit polynomial. -/
def digitW (p s : ℕ) [Fact p.Prime] :
    MvPolynomial σ ℤ →+* W p s (WP σ s (ZMod p)) :=
  expandW.comp (map (Int.castRingHom _))

/-- Powers removed formally in the factor variables. -/
def powers (p s : ℕ) (ε : ℝ) (T : ℕ) (i : Fin E) : ℕ :=
  p ^ (s - 1) * quota ε T i

variable (p s : ℕ) [Fact p.Prime]

/-- Polynomials to substitute into the formal expansion in direction `ℓ`. -/
def inputs (F : Form σ E) (ℓ : Fin 3) : Var (Fin E) → W p s (WP σ s (ZMod p)) :=
  Var.assign (fun i => digitW p s (F.g ℓ i))
    (digitW p s (discrepancy F.a ℓ)) (digitW p s (F.a (complementCoord ℓ)))

variable {p s}

/-- Common polynomial `Φ` whose jets we want to match. -/
def common (F : Form σ E) (f : WP (Fin 2) s (ZMod p)) : WP σ s (ZMod p) :=
  waeval ![digitW p s (F.a 0), digitW p s (F.a 1)] f

/-- Witness for the residual in direction `ℓ`. -/
def rep [NeZero s] (F : Form σ E) (ε ρ : ℝ) (T : ℕ) (f : WP (Fin 2) s (ZMod p)) (ℓ : Fin 3) :
    WP σ s (ZMod p) :=
  waeval (inputs p s F ℓ)
    (residual p (ρ * (T * (p : ℝ) ^ (s - 1))) powIdx (powers p s ε T)
      (pull (p := p) (fromDir ℓ) f))

end OAI.NumberTheory.ABC.Rational.Representatives
