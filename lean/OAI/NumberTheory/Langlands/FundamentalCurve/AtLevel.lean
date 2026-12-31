module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalResults
public import OAI.NumberTheory.Langlands.FundamentalCurve.Agreement
public import OAI.NumberTheory.Langlands.MotionSpectrum
public import OAI.NumberTheory.Langlands.ED.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.Standard
import OAI.NumberTheory.Langlands.ED.PencilClosure
import OAI.NumberTheory.Langlands.Base.BaseInputs
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.FundamentalCurve.ClosureResults
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.StageAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSetupAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.AgreementProof

/-!
# Bessel level and quaternion tape agreement over a valid base
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections ED
open scoped ED.Standard

/-- `fc:ht:bessel` and `fc:ht:quaternion`. -/
public theorem renewalAtLevel
    {B : Base} [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G]
    {m : PrimeMotion B.P G} (hm : m.IsLevel) :
    ∃ _ : B.R.NeutralTensor,
      (∃ (t : Tape B.P (1/50)) (l : t.Label G), l.RunSetup m) ∧
      (∀ close, MotionSpectrum m B.scalar close) ∧
      ∀ {L} {t : Tape B.P L} {l : t.Label G}, l.UnitPhase m →
        BesselLevel l m B.scalar ∧
        ∀ close, TapeAgreement l m B.scalar close := by
  obtain ⟨hs,n,_,fm⟩ := B.heightInputs
  let := LevelSetupAPI.proof
  refine ⟨n,hm.exists_runSetup_of_full,hm.motionSpectrum,?_⟩
  let := pencilExtension.{0}
  let := Renewal.StageAPI.proof
  let := renewalResults.saturation
  let := renewalResults.parade
  intro L t l h
  have k : l.RunSetup m := ⟨h, inferInstance, inferInstance, fm⟩
  exact ⟨renewalResults.bessel k hs, fun c =>
    TapeAgreement.of_spectrum k hs B.exists_ec (hm.motionSpectrum c)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
