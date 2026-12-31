module

public import OAI.NumberTheory.Langlands.LocalDefs
public import OAI.NumberTheory.Langlands.FieldContact
public import OAI.NumberTheory.Langlands.LocalWeil.Weil
public import OAI.NumberTheory.Langlands.TimeGroup.Unlambda

/-!
# Contact law at infinite places
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.NumberField TimeGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K] [FullLocal K]

/-- Explicit formula at archimedean places (Paper 2 Theorem 25.1.1),
in symmetric normalization. -/
class FullArchContact : Prop where
  formula {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
      {v : InfinitePlace F} (P : Prolong K ι v) :
    unlambda P.fieldContact = (LocalWeil.archLaw _).map P.locInf

end OAI.NumberTheory.Langlands
