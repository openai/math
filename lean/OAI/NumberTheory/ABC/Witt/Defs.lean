module

public import OAI.NumberTheory.ABC.Witt.Vec
public import OAI.NumberTheory.ABC.Witt.Weight

/-!
# Witt variables, Witt jets

Scalar polynomials `WP σ s R` on `σ` many Witt variables of length `s`
are ordinary multivariate polynomials on the slots, indexed by
`σ × Fin s`. We evaluate with `waeval` at a tuple of Witt vectors,
and put the variables themselves together as `wx` to construct Witt
vectors of polynomials.

`Jet` encodes congruence of two such polynomials through a weight.
`invDeriv` is the corresponding invariant derivative. `wt`, `scaledWt`
and `energy` are weights on the slots. Sum with multiplicity on monomials
using `Finsupp.weight`, and express degree bounds with `Deg`, etc.

See §2, in particular "Witt polynomials and jets" and "Substitution
and translation".
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

/-- Scalar polynomial. -/
abbrev WP (σ : Type*) (s : ℕ) (R : Type*) [CommSemiring R] :=
  MvPolynomial (σ × Fin s) R

variable {p s : ℕ} {σ τ R A : Type*} [CommRing R] [CommRing A]

/-- Slot weight. -/
def wt (p : ℕ) (i : σ × Fin s) : ℝ := (p : ℝ) ^ i.2.val

/-- Slot weight scaled by a factor depending on the variable. -/
def scaledWt (p : ℕ) (v : σ → ℝ) (i : σ × Fin s) : ℝ :=
  v i.1 * wt p i

/-- Slot energy. -/
def energy (p : ℕ) (i : σ × Fin s) : ℝ :=
  (i.2.val : ℝ) * wt p i

/-- Evaluate at a tuple of Witt vectors. This also serves for substitutions. -/
def waeval [Algebra R A] (x : σ → W p s A) : WP σ s R →ₐ[R] A :=
  aeval fun i => (x i.1).slot i.2

/-- Witt variable. -/
def wx (i : σ) : W p s (WP σ s R) :=
  W.mk fun j => X (i, j)

/-- A degree bound on a Witt vector of polynomials. -/
def WDeg (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Deg w (d * (p:ℝ)^j.val) (x.slot j)

/-- Lower bound on weights in a Witt vector of polynomials. -/
def WLow (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Low w (d * (p:ℝ)^j.val) (x.slot j)

/-- Homogeneity of a Witt vector of polynomials. -/
def WHomog (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Homog w (d * (p:ℝ)^j.val) (x.slot j)

/-- Each slot `j` has weight ≤ `jp^j`. This is the energy bound
if the variables are slots with `w = energy p`. -/
def WEnergy (w : τ → ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Deg w (j.val * (p:ℝ)^j.val) (x.slot j)

variable [Fact p.Prime]

/-- Translate by a tuple of Witt vectors. -/
def shift (z : σ → W p s R) : WP σ s R →ₐ[R] WP σ s R :=
  waeval fun i => W.map C (z i) + wx i

/-- Congruence of Witt jets through weight `d`. -/
def Jet (z : σ → W p s R) (d : ℝ) (f g : WP σ s R) : Prop :=
  High (wt p) d (shift z (f - g))

variable (p) in
/-- Formal translation with increment variables on the left. -/
def coadd : WP σ s R →ₐ[R] MvPolynomial ((σ × Fin s) ⊕ (σ × Fin s)) R :=
  waeval fun i => W.map (rename Sum.inr) (wx (p := p) i) + W.map (rename Sum.inl) (wx i)

variable (p) in
/-- Invariant derivative. -/
def invDeriv (m : σ × Fin s →₀ ℕ) : WP σ s R →ₗ[R] WP σ s R :=
  (coeffL m).comp (coadd p).toLinearMap

/-- Evaluate a Witt ring polynomial at the Witt variables (`wx`). -/
def expandW : MvPolynomial σ (W p s R) →+* W p s (WP σ s R) :=
  eval₂Hom (W.map C) wx

end OAI.NumberTheory.ABC.Witt
