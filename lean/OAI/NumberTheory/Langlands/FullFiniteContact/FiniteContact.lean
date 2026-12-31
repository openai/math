module

public import OAI.NumberTheory.Langlands.FieldContact
public import OAI.NumberTheory.Langlands.LocalDefs
public import OAI.NumberTheory.Langlands.KernelDefs

/-!
# Contact law at finite places
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory WeilDegree

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [FullLocal K] [HasContact K]

/-- Explicit formula at finite places (Paper 2 Theorem 25.1.1).
As there, it suffices to specify nonnegative slices; see also
`Prolong.good_fieldContact` (support, inversion law). -/
class FullFiniteContact : Prop where
  formula {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
      {v : FinPlace F} (P : Prolong K ι v) (m : ℕ) :
    P.fieldContact.restrict {z | z.1.toAdd = m * Real.log v.q} =
      ENNReal.ofReal (Real.log v.q) • mapOffOne P.locFin (kernelSlice P.W m)

end OAI.NumberTheory.Langlands
