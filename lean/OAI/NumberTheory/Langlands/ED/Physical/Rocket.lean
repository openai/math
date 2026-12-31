module

public import OAI.NumberTheory.Langlands.ED.Physical.Station
public import OAI.NumberTheory.Langlands.ED.Physical.Jump
public import OAI.NumberTheory.Langlands.MotionSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignmentTypes
import OAI.NumberTheory.Langlands.Base.Coherent

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

open FundamentalCurve

variable [Division]

theorem rocket [Division.Laws] [PencilExtension.{0}] [AnomalyAPI] [HaveLevelWave]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G]
    {B : Base} [B.Valid] [B.R.NeutralTensor]
    {m : PrimeMotion B.P G} (hm : m.IsLevel)
    (sp : MotionSpectrum m B.heightScalar true)
    {L : ℝ} {t : Tape B.P L} {l : t.Label G}
    (h : WindUp.Dictum l m B.heightScalar true) :
    ∃ p, IsPhysical B.heightScalar p ∧ Voyager B.heightScalar p := by
  let := m.toWave
  let := HaveLevelWave.laws_level hm
  let : Wave.Realizes (m.heightRep B.heightScalar true) := sp.realizes
  let : Nontrivial (m.height B.heightScalar true) :=
    Wave.Realizes.nontrivial (m.heightRep B.heightScalar true)
  choose u hu using jump h
  exact ⟨_,Spark.physical h.valid hu,Spark.embark h.valid hu⟩

end OAI.NumberTheory.Langlands.ED.Physical
