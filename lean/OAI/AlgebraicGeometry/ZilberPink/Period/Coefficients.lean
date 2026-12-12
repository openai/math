module

public import OAI.AlgebraicGeometry.ZilberPink.Period.RealizeDirection
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Vector

/-!
# Coefficients over ★ℂ
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard FormalFlags

abbrev InternalSystem.entryMatrix [M : World] (X : InternalSystem) (x : X.Place) (a : X.index.E) :
    Matrix X.rank.E X.rank.E (★ ℂ) :=
  of fun r c => ☆(MvPolynomial.eval x (X.X.ω a r c))

abbrev InternalSystem.connectionAt [M : World] [Arith M] (X : InternalSystem) [Finite X.index.E] (x : X.Place) :
    Coeff (★ ℂ) X.rank.E :=
  withForm (X.point x) (X.entryMatrix x)

lemma via_sum : ∀ᵂ M, ∀ {i : Ix} [Finite i.E]
    {f : i.E → ★ ℂ} {z : ★ ℂ} (g : iVec ℂ i.E),
    (∀ j, f j = ☆(g j)) → ☆((∑ j, g j) = z) → (∑ j, f j) = z := by
  eventually M =>
  intro i _ f z g h hz
  have e : f = asVec ℂ i.E g := by
    funext j
    rw [h, asVec_apply]
    simp only [id_toIx, Equiv.refl_apply]
    transfer; rfl
  rw [e]
  refine (‡(asVec_sum ℂ) i.E g).trans ?_
  transfer [hz]; exact hz

lemma connectionAt_entry : ∀ᵂ M, ∀ {X : InternalSystem} [Finite X.index.E] {x d D},
    Direction X D x d →
    ∀ r c, X.connectionAt x D r c = ☆(X.X.ω.atVec x d r c) := by
  eventually M =>
  intro X _ x d D h r c
  simp only [InternalSystem.connectionAt, withForm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine ‡via_sum ✧(fun a => d a * MvPolynomial.eval x (X.X.ω a r c)) ?_ ?_
  · intro j
    have a := (‡direction_iff X D x d).mp h j
    rw [a]
    simp only [InternalSystem.point, InternalSystem.entryMatrix, of_apply]
    transfer; rfl
  · transfer
    simp [Form.atVec, Matrix.sum_apply]

lemma connectionAt_product : ∀ᵂ M, ∀ {X : InternalSystem} [Finite X.index.E] [Finite X.rank.E] {x d e D E},
    Direction X D x d → Direction X E x e →
    ∀ r c, (X.connectionAt x D * X.connectionAt x E) r c =
      ☆((X.X.ω.atVec x d * X.X.ω.atVec x e) r c) := by
  eventually M =>
  intro X _ _ x d e D E h k r c
  rw [mul_apply]
  refine ‡via_sum ✧(fun a => X.X.ω.atVec x d r a * X.X.ω.atVec x e a c) ?_ ?_
  · intro j
    have a := ‡connectionAt_entry h r j
    have b := ‡connectionAt_entry k j c
    rw [a,b]
    transfer; rfl
  · transfer; rfl

lemma connectionAt_matrix : ∀ᵂ M, ∀ {X : InternalSystem} [Finite X.index.E] {x d D},
    Direction X D x d → X.connectionAt x D = asMat ℂ _ _ ✧(X.X.ω.atVec x d) := by
  eventually M =>
  intro X _ x d D h
  ext r c
  refine (‡connectionAt_entry h r c).trans ?_
  simp only [asMat, of_apply, id_toIx, Equiv.refl_apply]
  transfer; rfl

end OAI.AlgebraicGeometry.ZilberPink.Period
