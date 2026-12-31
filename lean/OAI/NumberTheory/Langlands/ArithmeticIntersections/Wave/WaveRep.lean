module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveDistributionSpec
public import OAI.NumberTheory.Langlands.FrequencyBound.Frequency
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeZ
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveChar
import OAI.NumberTheory.Langlands.Distribution
import OAI.NumberTheory.Langlands.PoleCoeff
import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.UOpsInduction
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic
import OAI.NumberTheory.Langlands.FrequencyAdd

/-!
# Distribution formula for finite representations by additivity
-/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave

open Analysis.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

private def Z (S : Set Nat.Primes) (h : Nat.Primes → Measure G)
    (x : URep.Class G) : Measure ℝ :=
  Measure.sum fun ρ => x.mult ρ • modeZ S h ρ

variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {W : LieWave G}

omit [IsCompactLie G] [BorelSpace G] in
private lemma Z_mode (ρ : UDual G) : Z S h ρ.val = modeZ S h ρ := by
  classical
  ext t ht
  rw [Z, Measure.sum_apply _ ht, tsum_eq_single ρ]
  · simp
  · intro r hr
    simp [URep.Class.mult_val, Ne.symm hr]

omit [IsCompactLie G] [BorelSpace G] in
private lemma Z_add (x y : URep.Class G) : Z S h (x + y) = Z S h x + Z S h y := by
  ext t ht
  simp only [Z, Measure.sum_apply _ ht, URep.Class.mult_add, add_smul, Measure.add_apply,
    ENNReal.tsum_add]

omit [IsCompactLie G] [BorelSpace G] in
lemma rep_mode (ρ : UDual G) : repZ S h ρ.urep = modeZ S h ρ := by
  change Z S h ρ.val.urep.cl = _
  rw [ρ.val.urep_cl, Z_mode]

omit [IsCompactLie G] [MeasurableSpace G] [BorelSpace G] in
private lemma hom (X : URep G) :
    (1 : URep.Class G).homDim X.cl = (1 : FRep ℂ G).homDim X.rep := by
  rw [← URep.Class.homDim_toClass, URep.Class.toClass_one,
    ← FRep.Class.homDim_cl]
  rfl

omit [IsCompactLie G] [BorelSpace G] in
private lemma Z_bound (hs : IsSpectrum S h) (x : URep.Class G) :
    FrequencyBound (Z S h x) ∧ (x.dim ≠ 0 → Z S h x ≠ 0) := by
  induction x using URep.Class.induction with
  | zero => simpa [Z] using FrequencyBound.zero
  | step u x ih =>
    rw [Z_add, Z_mode]
    exact ⟨(hs.modeZ_bound u).add ih.1, fun _ =>
      fun e => hs.modeZ_ne_zero u ((add_eq_zero_iff_of_nonneg bot_le bot_le).mp e).1⟩

omit [BorelSpace G] in
private lemma Z_form (hw : IsLieWave S h W) (x : URep.Class G)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    W.L (fun z => f z.1.toAdd * x.char z.2) =
      (1 : URep.Class G).homDim x * pole f - ∫ t, angFT f t ∂Z S h x := by
  induction x using URep.Class.induction with
  | zero => simpa [Z] using! hw.zero
  | step u x ih =>
    rw [Z_add, Z_mode, URep.Class.char_add, URep.Class.homDim_add_right,
      integral_add_measure ((hw.spectrum.modeZ_bound u).integrable_angFT hf hc)
        ((Z_bound hw.spectrum x).1.integrable_angFT hf hc)]
    simp_rw [Pi.add_apply, mul_add]
    change W.L ((fun z => f z.1.toAdd * u.char z.2) +
      (fun z => f z.1.toAdd * x.char z.2)) = _
    rw [hw.add (test_char u.urep hf hc) (test_char x.urep hf hc), ih, hw.char u hf hc,
      modeWave_eq, poleCoeff_eq]

    have hu := hom u.val.urep
    rw [u.val.urep_cl] at hu
    rw [hu]
    push_cast
    ring

omit [IsCompactLie G] [BorelSpace G] in
lemma rep_bound (hs : IsSpectrum S h) (X : URep G) :
    FrequencyBound (repZ S h X) ∧ (X.dim ≠ 0 → repZ S h X ≠ 0) := by
  simpa only [URep.dim_cl] using! Z_bound hs X.cl

omit [BorelSpace G] in
lemma rep_form (hw : IsLieWave S h W) (X : URep G) :
    WaveFormula W.L X (repZ S h X) := by
  intro f hf hc
  refine ⟨(rep_bound hw.spectrum X).1.integrable_angFT hf hc, ?_⟩
  simpa only [URep.char_cl, hom] using! Z_form hw X.cl hf hc

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave
