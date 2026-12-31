module

public import OAI.NumberTheory.Langlands.GaloisBasic
public import OAI.NumberTheory.Langlands.WD.Map

/-!
# Common algebraic models of Weil–Deligne pairs

Definitions for Paper 7, exact local compatibility. We consider isomorphism classes
of actual pairs, not any semisimplifications.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

variable {k l W : Type} [Field k] [Field l] [CharZero k] [CharZero l]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (ι : AlgClosure ℚ →+* k) (ι' : AlgClosure ℚ →+* l)

/-- Both pairs are realizations of one pair over the algebraic numbers. -/
def SameWD (X : WD k W) (Y : WD l W) : Prop :=
  ∃ M : WD (AlgClosure ℚ) W, (M.map ι).Iso X ∧ (M.map ι').Iso Y

variable (E : IntermediateField ℚ (AlgClosure ℚ))

/-- `E` is a field of rationality. -/
def WD.Rational (M : WD (AlgClosure ℚ) W) : Prop :=
  ∀ σ : AlgClosure ℚ ≃ₐ[E] AlgClosure ℚ, (M.map σ.toRingEquiv.toRingHom).Iso M

/-- Existence of an algebraic model with field of rationality `E`. -/
def RationalWD (X : WD k W) : Prop :=
  ∃ M : WD (AlgClosure ℚ) W, (M.map ι).Iso X ∧ M.Rational E

/-- `E` is a field of definition. -/
def DefinedWD (X : WD k W) : Prop :=
  ∃ M : WD E W, (M.map (ι.comp (algebraMap E (AlgClosure ℚ)))).Iso X

end OAI.NumberTheory.Langlands
