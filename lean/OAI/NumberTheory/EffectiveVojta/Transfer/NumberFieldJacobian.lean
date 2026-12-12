module

public import OAI.NumberTheory.EffectiveVojta.Transfer.JacobianGain
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.TheoryExtension

/-!
# Number-field Jacobian inequality

`NumberFieldJacobianBound` bounds the mean gain of a finite system of
logarithmic charts on a function field evaluated in an internal number
field of bounded degree. The gain includes a truncation penalty and
the bound is the log root discriminant plus an asymptotic error.

`Northcott` treats elements of bounded height.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open Module

universe u

variable {C : Type u} (M : ManySortedModel C) (F : Fam C)
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.Basic] [M.NumberFieldTheory F]

def NumberFieldJacobianBound : Prop :=
  (∃ n : ℕ, M.degree F ≤ n) →
  ∀ (H : M.R), Unlimited H →
  ∀ {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    (ev : K →+* M.ty F) (_hht : ∀ x, Modest H (M.height (ev x)))
    {I : Type} [Fintype I] [DecidableEq I] (b : Basis I K Ω[K⁄ℚ])
    {A : Type} [Fintype A] [Nonempty A]
    (f : A → I → K) (_hf : ∀ a i, f a i ≠ 0)
    (J : A → K) (_hJ : ∀ a, J a = b.det (fun i => OAI.NumberTheory.Vojta.Geometry.dlog ℚ (f a i)))
    (_hJ0 : ∀ a, J a ≠ 0),
  Minor H (M.mean (gain (ev ∘ J) (fun a i => ev (f a i))) - M.disc F)

def Northcott : Prop :=
  (∃ n : ℕ, M.degree F ≤ n) →
  ∀ x : M.ty F, Limited (M.height x) → IsAlgebraic ℚ x

/-- The bridge output. The event is outside even the degree bound and
the size of the chart system. -/
def ArithmeticEvent :=
  ∀ (C : Type u) (F : Fam C) [∀ c, Field (F c)] [∀ c, NumberField (F c)],
  ManySortedModel.Event fun M : ManySortedModel C => ∀ [M.Basic] [M.NumberFieldTheory F],
    NumberFieldJacobianBound M F ∧ Northcott M F

end OAI.NumberTheory.EffectiveVojta.Transfer
