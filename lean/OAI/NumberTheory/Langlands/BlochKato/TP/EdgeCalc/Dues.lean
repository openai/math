module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc.Crown
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact.Wave
public import OAI.NumberTheory.Langlands.FiniteContactTail.FiniteTail
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.MotionRational

/-!
# Finite-place dues away from kernel
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc

open scoped NNReal

open _root_.MeasureTheory TimeGroup ArithmeticIntersections FundamentalCurve
open scoped ENNReal

open Real Set Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (q : LieQuotient K)

def blot (A : ℝ) : Set (TimeGroup K) :=
  slab A ∩ {z | TimeGroup.map q.proj z ≠ 1}

omit [GalCompact K] [Stabilizers K] [HasContact K] in
lemma blot_ms (A : ℝ) : MeasurableSet (blot q A) :=
  (slab_ms _).inter (measurableSet_eq_fun (map_continuous _).measurable measurable_const).compl

def dues (A : ℝ) (v : FinPlace ℚ) : ℝ≥0∞ :=
  contactAt K v (blot q A)

private lemma local_blot (A : ℝ) (x : PlacePt K) :
    contactAt K x.rational (blot q A) = x.contact (blot q A) := by
  rw [← x.contactAvg_eq, PlacePt.contactAvg,
    ← lintegral_indicator_one (blot_ms ..), ← lintegral_indicator_one (blot_ms ..)]
  apply lintegral_conjAvg_class _ (measurable_const.indicator (blot_ms ..))
  intro a z
  have e : (a*z*a⁻¹).1 = z.1 := by simp [mul_comm a.1 z.1]
  have e' : TimeGroup.map q.proj (a*z*a⁻¹) = 1 ↔ TimeGroup.map q.proj z = 1 := by
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left]
  have eq : a*z*a⁻¹ ∈ blot q A ↔ z ∈ blot q A := by
    simp only [blot, mem_inter_iff, slab, mem_ofPred_eq, ne_eq, e, e']
  by_cases hz : z ∈ blot q A
  · erw [indicator_of_mem (eq.mpr hz), indicator_of_mem hz]
  · erw [indicator_of_notMem (mt eq.mp hz), indicator_of_notMem hz]

variable [FiniteContactTail K]

private lemma dues_tail (A : ℝ) :
    (∀ v, dues q A v ≠ ∞) ∧ ∀ᶠ v in cofinite, dues q A v = 0 := by
  let f := q.proj.comp (KF.subtype K (.id ℚ))
  let s := {z | |z.1.toAdd| ≤ A ∧ TimeGroup.map f z ≠ 1}
  let P (v : FinPlace ℚ) := Prolong.std K (.id ℚ) v
  have le (v : FinPlace ℚ) : dues q A v ≤ (P v).fieldContact s := by
    let t := ZF.subtype K (.id ℚ)
    have hv : (P v).pt.rational = (v : Place ℚ) := (P v).place
    conv_lhs => rw [dues, ← hv, local_blot]
    calc
      _ ≤ (P v).fieldContact (t ⁻¹' blot q A) := by
        rw [(P v).fieldContact_eq, Measure.smul_apply,
          (ZF.subtype_isOpenEmbedding _ _).measurableEmbedding.comap_apply,
          image_preimage_eq _ (ZF.subtype_surjective _ _), nsmul_eq_mul]
        apply le_mul_of_one_le_left'
        exact_mod_cast (Nat.add_one_le_iff.mpr (absDegree_pos _))
      _ ≤ _ := by
        refine measure_mono fun z h ↦ ⟨?_, h.2⟩
        have h1 : exp |z.1.toAdd| ≤ A := h.1
        linarith [add_one_le_exp |z.1.toAdd|]
  refine ⟨fun v ↦ ((le v).trans_lt (FiniteContactTail.finite (P v) f A)).ne, ?_⟩
  filter_upwards [FiniteContactTail.eventually_zero f A] with v hv
  exact nonpos_iff_eq_zero.mp ((le v).trans_eq (hv _))

lemma dues_total_ne (A : ℝ) : ∑' v, dues q A v ≠ ∞ := by
  obtain ⟨h,h'⟩ := dues_tail q A
  have hs : Set.Finite {v | dues q A v ≠ 0} := h'
  rw [tsum_eq_sum (s := hs.toFinset)]
  · exact (ENNReal.sum_lt_top.mpr (fun _ _ ↦ lt_top_iff_ne_top.mpr (h _))).ne
  intro v hv
  simpa using hv

lemma dues_ne (A : ℝ) (v) : dues q A v ≠ ∞ := (dues_tail q A).1 v
lemma dues_support (A : ℝ) : Set.Finite {v | dues q A v ≠ 0} := (dues_tail q A).2

variable [Wave K] [Wave.Laws K] [WaveContact K]

lemma dues_bound :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ A : ℝ, 1 ≤ A →
      ∑' v, dues q A v ≤ ENNReal.ofReal A ^ 2 * C := by
  obtain ⟨C,hc,hb⟩ := rim_cost (K := K)
  refine ⟨(∑' v, dues q (exp 1) v) + C,
    ENNReal.add_ne_top.mpr ⟨dues_total_ne _ _, hc⟩, fun A ha ↦ ?_⟩
  let f (w : Place ℚ) := contactAt K w (rim A)
  calc
    _ ≤ ∑' v, (dues q (exp 1) v + f v) := by
      refine ENNReal.tsum_le_tsum fun v ↦ le_trans (measure_mono ?_) (measure_union_le ..)
      rintro z ⟨hz,h⟩
      by_cases he : z ∈ slab (exp 1)
      · exact Or.inl ⟨he,h⟩
      · exact Or.inr ⟨hz,he⟩
    _ ≤ _ := by
      rw [ENNReal.tsum_add,mul_add]
      refine add_le_add (le_mul_of_one_le_left' (one_le_pow₀ (by simpa using ha))) ?_
      have b := hb A ha
      rw [WaveContact.lambda_eq_sum, Measure.sum_apply _ (rim_ms A)] at b
      exact (ENNReal.tsum_comp_le_tsum_of_injective
        (fun _ _ h ↦ Place.finite.inj h) f).trans b

end OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc
