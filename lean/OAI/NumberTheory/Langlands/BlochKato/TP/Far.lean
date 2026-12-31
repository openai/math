module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Money
public import OAI.NumberTheory.Langlands.ContactMarginal
import OAI.NumberTheory.Langlands.FiberBand

/-!
# Fee bound at positive time displacement, including finite primes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Langlands

open scoped NNReal

open Langlands.TimeGroup Set _root_.MeasureTheory
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

omit [HasContact K] in
private lemma far_time (x : PlacePt K) {b l : ℝ} (hb : 1 ≤ b) (hl : 0 ≤ l) :
    positiveMarginal x.rational.period (Icc b (b+l)) ≤
      ENNReal.ofReal (2 * (l + x.rational.period)) := by
  rcases x.hasPeriod.nonneg.eq_or_lt with h | hp
  · rw [← h, add_zero, positiveMarginal_zero]
    apply (Measure.restrict_le_self _).trans
    rw [withDensity_apply _ measurableSet_Icc]
    calc
      _ ≤ ∫⁻ _t in Icc b (b+l), ENNReal.ofReal 2 := by
        refine setLIntegral_mono' measurableSet_Icc (fun t ht ↦
          ENNReal.ofReal_le_ofReal ?_)
        have he : Real.exp (-2*t) ≤ 2⁻¹ := by
          rw [neg_mul, Real.exp_neg]
          exact inv_anti₀ (by norm_num) ((by linarith [ht.1] : (2:ℝ) ≤ 2*t+1).trans
            (Real.add_one_le_exp _))
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      _ = _ := by rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left,
        ENNReal.ofReal_mul (by norm_num)]
  rw [positiveMarginal_pos hp, ← x.hasPeriod.beta_time_pos hp]
  apply (Measure.restrict_le_self _).trans
  rw [Measure.map_apply (continuous_tau _).measurable measurableSet_Icc]
  let n := ⌊l / x.rational.period⌋₊
  let r := (n+1 : ℝ) * x.rational.period
  have hr : l < r := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have band : UnitBand x.D r :=
    ⟨n+1, by simp [r, x.hasPeriod.span_pos hp]⟩
  have sub : Icc b (b+l) ⊆ Ico b (b+r) :=
    fun _ h ↦ ⟨h.1,h.2.trans_lt (by linarith)⟩
  apply (measure_mono (preimage_mono sub)).trans
  rw [x.hasPeriod.beta_Ico band]
  have hn : (n : ℝ) * x.rational.period ≤ l :=
    (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  exact ENNReal.ofReal_le_ofReal (by unfold r; linarith)

variable [ContactMarginal K]

lemma contact_far (x : PlacePt K) {b l : ℝ} (hb : 1 ≤ b) (hl : 0 ≤ l) :
    x.contact {z | z.1.toAdd ∈ Icc b (b+l)} ≤
      ENNReal.ofReal (2 * (l + x.rational.period)) := by
  have h := far_time x hb hl
  have hs : Icc b (b+l) ⊆ Ioi 0 := fun _ h ↦ lt_of_lt_of_le (by linarith) h.1
  rwa [← ContactMarginal.positive x, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr hs, Measure.map_apply continuous_fst.toAdd.measurable measurableSet_Icc] at h

lemma ShieldAt.far {x : PlacePt K} {F G : Profile K} {b l H : ℝ}
    (hb : 1 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ H)
    (hp : ∀ a z, z ∈ x.D → 0 < F a → 0 < G (a*z) →
      z.1.toAdd ∈ Icc b (b+l) ∧ scale a * max (F a) (G (a*z)) ≤ H) :
    ShieldAt F G x (2 * (l + x.rational.period) * H) := by
  have ht : IsProperMap (fun z : TimeGroup K ↦ z.1.toAdd) :=
    isProperMap_fst_of_compactSpace
  have cs := ht.isCompact_preimage (isCompact_Icc (a := b) (b := b+l))
  refine ⟨Profile.strip cs.measurableSet cs.closure (NNReal.mk H hh), ?_,
    fun a z hz ha hg ↦ ?_⟩
  · rw [Profile.fee_strip, mul_comm _ H, ENNReal.ofReal_mul hh]
    have e : ENNReal.ofReal H = (NNReal.mk H hh : ℝ≥0∞) :=
      @ENNReal.ofReal_coe_nnreal (NNReal.mk H hh)
    rw [e]
    exact mul_le_mul_right (contact_far x hb hl) _
  · obtain ⟨ht,h⟩ := hp _ _ hz ha hg
    rw [Profile.coe_strip, indicator_of_mem]
    · exact h
    exact ht

end OAI.NumberTheory.Langlands.BlochKato.TP
