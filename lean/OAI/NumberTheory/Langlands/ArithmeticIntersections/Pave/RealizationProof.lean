module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Api
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Draw
import OAI.NumberTheory.Langlands.RankedScoreGrid
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Simplex age integration
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
open Set MeasureTheory

variable {ι : Type} [Fintype ι] {h a : ℝ} {r : ι → ℝ}

def pay (n : ℕ) (x : ℝ) : ℝ := if 0 < x then x ^ n else 0

lemma measurable_pay (n : ℕ) : Measurable (pay n) :=
  .ite measurableSet_Ioi (measurable_id.pow_const _) measurable_const

lemma norm_pay_le (n : ℕ) {x : ℝ} (hx : x ≤ 1) : ‖pay n x‖ ≤ 1 := by
  unfold pay
  split_ifs with h
  · rw [Real.norm_of_nonneg (pow_nonneg h.le _)]
    exact pow_le_one₀ h.le hx
  · simp

lemma face_le_one (hh : 0 ≤ h) (hr : 0 ≤ r) {z : ℝ × (ι → ℝ)} (hy : 0 ≤ z.2) :
    face h r z ≤ 1 :=
  max_le ((sub_le_self _ (Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (hy i))).trans
    (sub_le_self _ (div_nonneg (le_max_right ..) hh))) zero_le_one

private lemma int_pay (n : ℕ) {d : ℝ} (hd : d ≤ 1) :
    (∫ x in d-1..d, pay n x) = (max d 0) ^ (n+1) / (n+1 : ℝ) := by
  have : pay n = (Ioi 0).indicator (fun x : ℝ => x ^ n) := by ext; simp [pay, indicator]
  have e : Ioc (d - 1) d ∩ Ioi 0 = Ioc 0 (max d 0) := by
    ext x; simp; grind
  rw [this, intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Ioi,
    e, ← intervalIntegral.integral_of_le (le_max_right ..), integral_pow]
  simp

lemma int_age (n : ℕ) (ha : 0 ≤ a) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (y : ι → ℝ) (hy : 0 ≤ y) :
    (∫ t in Ioc 0 h, pay n (face h r (t, y) - a)) =
    h / (n+1 : ℝ) * (max (1 - a - ∑ i, r i * y i) 0) ^ (n+1) := by
  let d := 1 - a - ∑ i, r i * y i
  have hd : d ≤ 1 :=
    (sub_le_self _ (Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (hy i))).trans (sub_le_self _ ha)
  rcases hh.eq_or_lt with e|hh
  · simp [← e]
  have e (x : ℝ) : pay n (max x 0 - a) = pay n (x - a) := by
    rcases le_total 0 x with h|h
    · rw [max_eq_left h]
    · rw [max_eq_right h, pay, pay, ite_eq_right (sub_nonpos.mpr ha).not_gt,
        ite_eq_right (sub_nonpos.mpr (h.trans ha)).not_gt]
  trans ∫ t in Ioc 0 h, pay n (d - t / h)
  · refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    rw [face, e, max_eq_left ht.1.le]
    congr 1
    dsimp [d, affine]
    ring
  rw [← intervalIntegral.integral_of_le hh.le,
    intervalIntegral.integral_comp_sub_div (pay n) hh.ne', div_self hh.ne', zero_div, sub_zero,
    int_pay n hd, smul_eq_mul]
  dsimp [d]
  ring

lemma int_face (n : ℕ) (ha : 0 ≤ a) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    (∫ z in Ioc 0 h ×ˢ (univ.pi fun _ => Ioc 0 1), pay n (face h r z - a)) =
    h / (n+1 : ℝ) * tail n r a := by
  have e : volume.restrict (univ.pi fun _ => Ioc 0 1) =
      volume.restrict (Icc (0 : ι → ℝ) 1) :=
    Measure.restrict_congr_set Measure.univ_pi_Ioc_ae_eq_Icc
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, e, integral_prod_symm]
  · rw [tail, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc (fun y hy => int_age n ha hh hr y hy.1)
  · have : IsFiniteMeasure (volume.restrict (Icc (0 : ι → ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    refine Integrable.of_bound ((measurable_pay _).comp
      ((continuous_face h r).measurable.sub_const a)).aestronglyMeasurable 1 ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)] with z hz
    exact norm_pay_le n ((sub_le_self _ ha).trans (face_le_one hh hr hz.2.1))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave

/-!
# Integrals over a frame payload
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
open Set MeasureTheory Search.Payload

variable {ι : Type} [Fintype ι] {a : ℝ} {r : ι → ℝ} {b c d : Block}

lemma drawing_le_one (hb : 0 ≤ b.h) (hr : 0 ≤ r) (x : Ω ι) : drawing b r x ≤ 1 := by
  rw [drawing, indicator]
  split_ifs with h
  · obtain ⟨p, -, rfl⟩ := id h
    rw [box_event] at h
    exact face_le_one hb hr (fun i => (h.2.2 i).1.le)
  · exact zero_le_one

lemma min_drawing_sq (e : b.h = c.h) (r : ι → ℝ) (x : Ω ι) :
    min (drawing b r x) (drawing c r x) ^ 2 = drawing b r x * drawing c r x := by
  have h₁ := drawing_nonneg b r x
  have h₂ := drawing_nonneg c r x
  unfold drawing at *
  simp only [indicator] at *
  split_ifs <;> simp_all [sq]

private lemma int_law {F : Cell ι} {u v : ℝ} (hu : 0 ≤ u)
    {f : Ω ι → ℝ} (m : Measurable f) (i : Integrable f (law F u v)) (z : f ⊥ = 0) :
    (∫ x, f x ∂law F u v) = u * ∫ p in F.region, f (point p) := by
  rw [law] at i ⊢
  rw [integral_add_measure i.left_of_add_measure i.right_of_add_measure,
    integral_smul_measure, integral_map measurable_point.aemeasurable m.aestronglyMeasurable,
    ENNReal.toReal_ofReal hu, integral_smul_measure, integral_dirac' _ _ m.stronglyMeasurable,
    z, smul_zero, add_zero, smul_eq_mul]

private lemma min_draw (n : ℕ) (ha : 0 ≤ a) (e : b.h = c.h) (r : ι → ℝ) (p : Pt ι) :
    pay n (min (drawing b r (point p)) (drawing c r (point p)) - a) =
    (point ⁻¹' ((box b 0 1).event ∩ (box c 0 1).event)).indicator
      (fun p => pay n (face b.h r p.2 - a)) p := by
  simp only [indicator, mem_preimage, mem_inter_iff]
  split_ifs with h
  · rw [drawing, drawing, indicator_of_mem h.1, indicator_of_mem h.2, cases_point, cases_point,
      e, min_self]
  · rw [pay, ite_eq_right (not_lt_of_ge (sub_nonpos.mpr ?_))]
    rcases not_and_or.mp h with h|h
    · exact min_le_iff.mpr (.inl (by rwa [drawing, indicator_of_notMem h]))
    · exact min_le_iff.mpr (.inr (by rwa [drawing, indicator_of_notMem h]))

omit [Fintype ι] in
private lemma region_inter (hb : b ≤ d) (e : b.h = c.h) :
    (box d 0 1).region ∩ point ⁻¹' ((box b 0 1).event ∩ (box c 0 1).event) =
    (b.band ∩ c.band) ×ˢ Ioc 0 b.h ×ˢ (univ.pi fun _ : ι => Ioc (0:ℝ) 1) := by
  ext p
  rw [mem_inter_iff, mem_preimage, mem_inter_iff, Cell.point_mem_event, Cell.point_mem_event]
  constructor
  · rintro ⟨⟨-, ⟨h, -⟩, -⟩, ⟨u, k, s⟩, v, -⟩
    exact ⟨⟨u, v⟩, ⟨h, k⟩, s⟩
  · rintro ⟨⟨u, v⟩, ⟨h, k⟩, s⟩
    exact ⟨⟨hb.1 u, ⟨h, k.trans hb.2⟩, s⟩, ⟨u, k, s⟩, v, k.trans e.le, s⟩

lemma Canvas.int {S L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {w : ℝ}
    {P : Pavement ι S L} {s t : ι → S} {G : Grid (Ω ι) L} (C : Canvas w P d s t G)
    (n : ℕ) (hw : 0 < w) (ha : 0 ≤ a) (hh : 0 ≤ b.h) (hb : b ≤ d) (e : b.h = c.h)
    (hr : 0 ≤ r) :
    (∫ x, pay n (min (drawing b r x) (drawing c r x) - a) ∂G.law) =
    rk (⊤ : L) / w * volume.real (b.band ∩ c.band) * b.h * tail n r a / (n+1 : ℝ) := by
  have m : Measurable fun x => pay n (min (drawing b r x) (drawing c r x) - a) :=
    (measurable_pay n).comp (((measurable_drawing b r).min (measurable_drawing c r)).sub_const a)
  rw [C.law, int_law (div_nonneg (rk_nonneg _) hw.le) m]
  · simp_rw [min_draw n ha e]
    rw [setIntegral_indicator (((box b 0 1).upperEvent.1.inter (box c 0 1).upperEvent.1).preimage
      measurable_point), region_inter hb e, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_fun_snd (fun z => pay n (face b.h r z - a)), int_face n ha hh hr,
      smul_eq_mul, measureReal_restrict_apply MeasurableSet.univ, univ_inter]
    ring
  · rw [← C.law]
    exact .of_bound m.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x =>
      norm_pay_le _ ((sub_le_self _ ha).trans ((min_le_left ..).trans (drawing_le_one hh hr x))))
  · simp [pay, drawing, ha]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave

/-!
# Pavement theory via the payload rectangle theorem
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
open Set MeasureTheory

private lemma pow {x : ℝ} (n : ℕ) (hx : 0 ≤ x) : pay (n+1) x = x ^ (n+1) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, pay]
  · rw [pay, ite_eq_left h]

public lemma theory [Search.PayloadResults] : Theory := by
  refine ⟨fun {ι S L} _ _ _ _ {P w} R => ⟨fun hd _ _ h => R.exists_canvas hd h,
    fun hb => R.complemented hb, ?_, ?_, ?_, ?_⟩⟩
  · intro b hb s r hr a ha
    obtain ⟨t, ht⟩ := R.other s
    obtain ⟨G, C⟩ := R.exists_canvas hb ht
    have g := C.realizes hb le_rfl hr
    have e := C.int 0 R.pos ha hb.h_nonneg le_rfl (c := b) rfl hr
    have : (fun x => pay 0 (min (drawing b r x) (drawing b r x) - a)) =
        {x | a < drawing b r x}.indicator (fun _ => (1:ℝ)) := by
      ext; simp [pay, indicator]
    rw [this, integral_indicator (g.event_gt a).1, setIntegral_const, inter_self,
      hb.volume_real_band] at e
    rw [← g.cut_gt, G.rk_cut (g.event_gt a)]
    simpa using e
  · intro b hb s r hr
    obtain ⟨t, ht⟩ := R.other s
    obtain ⟨G, C⟩ := R.exists_canvas hb ht
    rw [(C.realizes hb le_rfl hr).mean]
    have e := C.int (0+1) R.pos le_rfl hb.h_nonneg le_rfl (c := b) rfl hr
    simp_rw [min_self, sub_zero, fun x => pow 0 (drawing_nonneg b r x), inter_self,
      hb.volume_real_band] at e
    norm_num at e
    exact e
  · intro b hb s r hr a ha
    obtain ⟨t, ht⟩ := R.other s
    obtain ⟨G, C⟩ := R.exists_canvas hb ht
    have g := C.realizes hb le_rfl hr
    have e := C.int 1 R.pos ha hb.h_nonneg le_rfl (c := b) rfl hr
    have p (x : ℝ) : pay 1 x = max x 0 := by
      rcases lt_or_ge 0 x with h|h
      · simp [pay, h, h.le]
      · simp [pay, h, h.not_gt]
    simp_rw [min_self, p, inter_self, hb.volume_real_band] at e
    norm_num at e
    rw [g.law, integral_map g.meas.aemeasurable]
    · exact e
    · exact ((measurable_id.sub_const a).max measurable_const).aestronglyMeasurable
  · intro d b c hd hb hc hb' hc' h s r hr
    obtain ⟨t, ht⟩ := R.other s
    obtain ⟨G, C⟩ := R.exists_canvas hd ht
    rw [(C.realizes hb hb' hr).pair (C.realizes hc hc' hr)]
    have e := C.int (1+1) R.pos le_rfl hb.h_nonneg hb' h hr
    simp_rw [sub_zero, fun x => pow 1 (le_min (drawing_nonneg b r x) (drawing_nonneg c r x)),
      show 1 + 1 = 2 from rfl, min_drawing_sq h] at e
    norm_num at e
    exact e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
