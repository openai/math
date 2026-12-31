module

public import OAI.NumberTheory.Langlands.FiniteRS.Pivot
public import OAI.NumberTheory.Langlands.MGL.UnipQ
import OAI.MeasureTheory.Langlands.QuotientHaarExistence

/-! # Specializing to standard quotient measure. -/

public section

namespace OAI.NumberTheory.Langlands.FiniteRS

open MeasureTheory.Langlands

open _root_.MeasureTheory

variable (m : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K]

theorem isMeasure_qHaar (dn : Measure (MGL.unip m K)) (dg : Measure (MGL m K))
    [hn : dn.IsHaarMeasure] [hg : dg.IsHaarMeasure] :
    IsMeasure (qHaar (MGL.unip m K).subtype dn dg) where
  sigmaFinite := inferInstance
  qhaar := by
    let : SecondCountableTopology (MGL.unip m K) :=
      inferInstanceAs (SecondCountableTopology ↥(MGL.unip m K : Set (MGL m K)))
    refine ⟨dn, dg, inferInstance, inferInstance, isQHaar_qHaar ?_ _ _⟩
    exact MGL.isClosed_unip.isClosedEmbedding_subtypeVal

theorem isMeasure_unipLocalQ : IsMeasure (MGL.unipLocalQ m K) :=
  isMeasure_qHaar _ _ _ _

end OAI.NumberTheory.Langlands.FiniteRS
