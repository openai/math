module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Localized discrete instances on number fields

For measure-theoretic purposes, `open scoped OAI.NumberTheory.Langlands.DiscreteField` equips an
*abstract*
number field `F` with the discrete topology and sigma-algebra. Do not rely on this when
there might already be instances (e.g., `ℚ`). These are low-priority fallback instances;
prefer to keep the scope as local as possible.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.DiscreteField

scoped instance (priority := 10) topology {F : Type} [Field F] [NumberField F] :
    TopologicalSpace F := ⊥

scoped instance (priority := 10) measurable {F : Type} [Field F] [NumberField F] :
    MeasurableSpace F := ⊤

variable {F : Type} [Field F] [NumberField F]

scoped instance (priority := 10) instDiscreteTopology : DiscreteTopology F := ⟨rfl⟩

scoped instance (priority := 10) instBorelSpace : BorelSpace F :=
  ⟨(borel_eq_top_of_discrete).symm⟩

scoped instance (priority := 10) instCountable : Countable F :=
  (Module.finBasis ℚ F).equivFun.injective.countable

end OAI.NumberTheory.Langlands.DiscreteField
