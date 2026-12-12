module

public import OAI.NumberTheory.EffectiveVojta.Transfer.JacobianGain
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.HeightSubfields

/-!
# Rational logarithmic Jacobian bound

For a purely transcendental field embedding into the internal rationals of
a model; assume height control, small constants and independence of the image
of its basis over the small field. For any finite family of charts, the mean
net gain (log absolute value of Jacobian determinant, minus one-step penalty,
pointwise maximum over the charts) is bounded above by little-o of the height
scale.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open Module IntermediateField

universe u

def RationalLogJacobianBound {C : Type u} (M : ManySortedModel C) [M.Basic] [M.NumberFieldTheory .rat] : Prop :=
  ∀ (H : M.R) (h : Unlimited H)
    {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] (φ : E →+* M.Q),
    (∀ z : k, φ (algebraMap k E z) ∈ M.smallField .rat h) →
    (∀ z : E, Modest H (M.height (φ z))) →
  ∀ {I : Type} [Fintype I] [DecidableEq I] (x : I → E),
    AlgebraicIndependent k x →
    AlgebraicIndependent (M.smallField .rat h) (φ ∘ x) →
    adjoin k (Set.range x) = ⊤ →
  ∀ (b : Basis I E Ω[E⁄k])
    {A : Type} [Fintype A] [Nonempty A]
    (y : A → I → E) (J : A → E),
    (∀ a, J a = b.det (fun i => OAI.NumberTheory.Vojta.Geometry.dlog k (y a i))) →
    (∀ a, J a ≠ 0) →
    Minor H (M.mean (gain (φ ∘ J) (fun a i => φ (y a i))))

end OAI.NumberTheory.EffectiveVojta.Transfer
