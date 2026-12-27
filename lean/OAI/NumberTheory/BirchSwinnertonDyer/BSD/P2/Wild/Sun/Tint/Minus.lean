module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun.Plus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun.Amplify
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Density on − and the archimedean conclusion
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise

namespace Tint
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (T : Tint P)

variable {c : Ω → ℝ}

/-- Intermediate data. -/
structure Evening (ω : Ω) (k : ℝ) : Prop where
  nn : 0 ≤ k
  plus : Scaled T.clean false (T.μ ω false) k
  negative : Scaled (-T.clean) false (T.μ ω false) k
  comp : Compose (T.μ ω)
  ac : (T.μ ω true).restrict T.clean ≪ volume

lemma twice_clean : ∀ᵐ ω ∂P, T.μ ω true (T.clean \ ((2*·) ⁻¹' T.clean)) = 0 := by
  let s := T.clean \ ((2*·) ⁻¹' T.clean)
  have ms : MeasurableSet s := T.clean_meas.diff (T.clean_meas.preimage (by fun_prop))
  have ae : ∀ᵐ x ∂volume, 0 < 2*x → 2*x ∈ T.clean :=
    (volume.quasiMeasurePreserving_smul (by norm_num)).ae T.clean_full
  have null : volume s = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp ae)
    exact (fun x hx h => hx.2 (h (mul_pos zero_lt_two (T.clean_pos hx.1))))
  have m := T.mean true ms sdiff_subset
  have n : ideal true s = 0 := withDensity_absolutelyContinuous _ _ null
  exact (lintegral_eq_zero_iff (T.meas true ms)).mp (m.trans n)

lemma evening (hc : UnitPaid P c)
    (h : ∀ᵐ ω ∂P, Scaled T.clean false (T.μ ω false) (c ω)) :
    ∀ᵐ ω ∂P, T.Evening ω (c ω) := by
  filter_upwards [h,T.twice_clean,T.reflect,T.comp] with ω hp hn nr cop
  refine ⟨hc.nonneg _, hp, nr _ hp, cop, ?_⟩
  intro s hs
  let J := s ∩ T.clean ∩ ((2*·) ⁻¹' T.clean)
  have e := cop.double_minus (T.loc ω) (s := J) fun _ hx => T.clean_pos hx.1.2
  have v : volume ((2*·) '' J) = 0 := by
    refine measure_mono_null ?_ ((volume.quasiMeasurePreserving_smul (r := 2⁻¹) (by norm_num)).preimage_null hs)
    rintro _ ⟨x,hx,rfl⟩
    simpa using hx.1.1
  have z := hp.ac v
  rw [Measure.restrict_eq_self _ (by rintro _ ⟨x,hx,rfl⟩; exact hx.2)] at z
  rw [Measure.restrict_apply' T.clean_meas]
  refine measure_mono_null ?_ (measure_union_null (nonpos_iff_eq_zero.mp (e.trans_eq z)) hn)
  unfold J
  tauto_set

variable {T} {ω : Ω} {k : ℝ}

lemma Evening.upper (h : T.Evening ω k) :
    ∀ᵐ x ∂volume, 0 < x → g (T.μ ω true) x ≤ k * idDensity x := by
  have plus : ∀ᵐ y ∂volume,
      Spot (T.μ ω false) y ∧ (0 < y → g (T.μ ω false) y = k * idDensity y) := by
    filter_upwards [(T.loc ω false).spot, T.clean_full,
      h.plus.density h.nn (T.loc _ _) T.clean_meas] with y hy m d
    exact ⟨hy, fun p => d (m p)⟩
  filter_upwards [(T.loc ω true).spot,
    (volume.quasiMeasurePreserving_smul (show (2:ℝ) ≠ 0 by norm_num)).ae plus] with x s e hx
  refine (h.comp.double s e.1).trans_eq ?_
  rw [smul_eq_mul] at e
  rw [e.2 (by positivity), idDensity_of_pos hx, idDensity_of_pos (by positivity)]
  have p {y} (hy : 0 < y) : 0 < 1 - Real.exp (-y) := by simpa using hy
  have := p hx
  have := p (mul_pos hx zero_lt_two)
  field_simp
  rw [mul_two,neg_add,Real.exp_add]
  ring

def gap (k : ℝ) (d : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (k * idDensity x - d x)

lemma gap_add {d : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hk : 0 ≤ k) (dm : Measurable d) (dn : ∀ x, 0 ≤ d x)
    (le : ∀ᵐ x ∂volume, x ∈ s → d x ≤ k * idDensity x) :
    gap k d s + (volume.withDensity (fun x => ENNReal.ofReal (d x))) s =
      ENNReal.ofReal k * ideal false s := by
  rw [gap, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_add_right _ dm.ennreal_ofReal]
  rw [ideal, withDensity_apply _ hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ((ae_restrict_iff' hs).mpr ?_)
  filter_upwards [le] with x hx xm
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hx xm)) (dn _), sub_add_cancel, ENNReal.ofReal_mul hk]
  rfl

lemma gap_paid (hc : UnitPaid P c)
    (he : ∀ᵐ ω ∂P, T.Evening ω (c ω))
    {s} (hs : MeasurableSet s) (sub : s ⊆ T.clean) (fin : ideal true s ≠ ∞) :
    Paid P (fun ω => gap (c ω) (g (T.μ ω true)) s) (gap 1 conjDensity s) := by
  have p := hc.mul (ideal false s)
  have q : Paid P (fun ω => T.μ ω true s) _ :=
    ⟨(T.meas true hs).aemeasurable, T.mean true hs sub⟩
  have eq : ∀ᵐ ω ∂P, gap (c ω) (g (T.μ ω true)) s + T.μ ω true s =
      ENNReal.ofReal (c ω) * ideal false s := by
    filter_upwards [he] with ω h
    have e := (T.loc _ _).smooth_restrict T.clean_meas h.ac
    rw [show T.μ ω true s = smooth (T.μ ω true) s by
      rw [← Measure.restrict_eq_self _ sub, ← e, Measure.restrict_eq_self _ sub]]
    exact gap_add hs h.nn (measurable_g _) (g_nonneg _)
      (h.upper.mono fun _ hx m => hx (T.clean_pos (sub m)))
  constructor
  · apply (p.meas.sub q.meas).congr
    filter_upwards [eq,q.finite fin] with ω h lt
    exact (ENNReal.eq_sub_of_add_eq lt.ne h).symm
  · have e : gap 1 conjDensity s + ideal true s = ideal false s := by
      simpa using! gap_add hs zero_le_one continuous_conjDensity.measurable (fun x => (conjDensity_pos x).le)
        (Eventually.of_forall fun _ m => by
          rw [one_mul]
          exact conjDensity_le_idDensity (ne_of_gt (T.clean_pos (sub m))))
    apply (ENNReal.add_left_inj fin).mp
    rw [e, ← q.mean, ← lintegral_add_right _ (T.meas true hs)]
    exact (lintegral_congr_ae eq).trans p.mean

lemma gap_decay : gap 1 conjDensity (Ioi 1) < ∞ := by
  rw [gap,withDensity_apply _ measurableSet_Ioi]
  have int : Integrable (fun x => Real.exp (-x) * (idDensity 1 + 1/2)) (volume.restrict (Ioi 1)) :=
    (integrableOn_exp_neg_Ioi 1).mul_const _
  refine lt_of_le_of_lt ?_ int.lintegral_lt_top
  refine setLIntegral_mono' measurableSet_Ioi (fun x (hx : 1 < x) => ?_)
  have eq := idDensity_pos_sub (show 0 < x by linarith)
  rw [idDensity_neg] at eq
  have q := conjDensity_add_neg x
  rw [conjDensity_neg] at q
  rw [show 1 * idDensity x - conjDensity x =
    Real.exp (-x) * (idDensity x + conjDensity x) by linarith]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (add_le_add (idDensity_le one_pos hx.le) (conjDensity_le x)) (Real.exp_pos _).le)

lemma gap_finite (hc : UnitPaid P c)
    (he : ∀ᵐ ω ∂P, T.Evening ω (c ω)) :
    ∀ᵐ ω ∂P, gap (c ω) (g (T.μ ω true)) (Ioi 1 ∩ T.clean) < ∞ := by
  let s (n : ℕ) := Ioc 1 (n:ℝ) ∩ T.clean
  have hs n : MeasurableSet (s n) := measurableSet_Ioc.inter T.clean_meas
  have cover : Ioi 1 ∩ T.clean = ⋃ n, s n := by
    ext x
    rw [mem_iUnion]
    constructor
    · obtain ⟨n,hn⟩ := exists_nat_ge x
      exact fun hx => ⟨n,⟨hx.1,hn⟩,hx.2⟩
    · rintro ⟨n,h⟩; exact ⟨h.1.1,h.2⟩
  have m : Monotone s := fun _ _ h _ hx => ⟨⟨hx.1.1,hx.1.2.trans (by exact_mod_cast h)⟩,hx.2⟩
  have paid n := gap_paid hc he (hs n) inter_subset_right (by
    rw [← T.mean _ (hs n) inter_subset_right]
    exact ne_top_of_le_ne_top (T.finite _ (isCompact_Icc (a := 1) (b := (n:ℝ))) (by simp))
      (lintegral_mono fun _ => measure_mono (fun _ hx => ⟨hx.1.1.le,hx.1.2⟩)))
  simp only [cover,m.measure_iUnion]
  refine ae_lt_top' (AEMeasurable.iSup fun n => (paid n).meas) ?_
  rw [lintegral_iSup' (fun n => (paid n).meas)
    (Eventually.of_forall fun _ _ _ e => measure_mono (m e))]
  simp_rw [(paid _).mean]
  rw [← m.measure_iUnion, ← cover]
  exact ((measure_mono inter_subset_left).trans_lt gap_decay).ne

lemma Evening.neg_value (h : T.Evening ω k) :
    ∀ᵐ x ∂volume, x < 0 → g (T.μ ω false) x = k * idDensity x := by
  filter_upwards [h.negative.density h.nn (T.loc _ _) (T.clean_meas.neg),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae T.clean_full] with x eq m hx
  exact eq (m (neg_pos.mpr hx))

lemma half_idDensity {x : ℝ} (hx : 0 < x) : 1/2 ≤ idDensity x := by
  linarith [idDensity_pos_sub hx,idDensity_nonneg (-x)]

/-- A deficit at a single regular positive time forces a
uniform a.e. lower bound on the gap over the entire tail. -/
lemma Evening.deficit (h : T.Evening ω k) {t : ℝ} (ht : 0 < t) (p : Spot (T.μ ω true) t) :
    ∀ᵐ x ∂volume, t < x →
      k / 2 - (1 + Real.exp (-t)) * g (T.μ ω true) t ≤
        k * idDensity x - g (T.μ ω true) x := by
  have q := (volume.measurePreserving_sub_left t).quasiMeasurePreserving
  filter_upwards [(T.loc ω true).spot, h.upper, q.ae (T.loc ω false).spot,
    q.ae h.neg_value] with x px up py ne xt
  have add : x + (t-x) = t := by ring
  have pc : Spot (T.μ ω (true ^^ false)) (x + (t-x)) := by rw [add]; exact p
  have b := h.comp.central one_pos (Real.exp_pos (-t)) px py pc
  rw [ne (by linarith), add, Bool.xor_false, one_mul, ← mul_assoc,
    ← Real.exp_add, mul_left_comm _ k, show x + -t = -(t-x) by ring,
    ← idDensity_neg, neg_sub] at b
  have guard {y} (hy : 0 < y) : k / 2 ≤ k * idDensity y := by
    rw [← mul_one_div k]
    exact mul_le_mul_of_nonneg_left (half_idDensity hy) h.nn
  rcases min_le_iff.mp b with b|b
  · linarith [guard (ht.trans xt)]
  · linarith [guard (sub_pos.mpr xt), up (ht.trans xt)]

lemma Evening.close (h : T.Evening ω k)
    (fin : gap k (g (T.μ ω true)) (Ioi 1 ∩ T.clean) < ∞) :
    ∀ᵐ t ∂volume, 0 < t → k * rate true t ≤ g (T.μ ω true) t := by
  filter_upwards [(T.loc ω true).spot] with t p ht
  rw [rate, conjDensity, ← mul_div_assoc, mul_one, ← div_div, div_le_iff₀' (by positivity)]
  by_contra! bad
  let δ := k / 2 - (1 + Real.exp (-t)) * g (T.μ ω true) t
  have lt : (∫⁻ _ : ℝ in Ioi (t+1) ∩ T.clean, ENNReal.ofReal δ) < ∞ := by
    refine lt_of_le_of_lt ?_ ((measure_mono (show Ioi (t+1) ∩ T.clean ⊆ _ from
      inter_subset_inter_left T.clean (Ioi_subset_Ioi (by linarith)))).trans_lt fin)
    rw [gap, withDensity_apply _ (measurableSet_Ioi.inter T.clean_meas)]
    refine lintegral_mono_ae ((ae_restrict_iff' (measurableSet_Ioi.inter T.clean_meas)).mpr ?_)
    filter_upwards [h.deficit ht p] with x hx m
    exact ENNReal.ofReal_le_ofReal (hx ((show t < t+1 by linarith).trans m.1))
  have v : volume (Ioi (t+1) ∩ T.clean) = volume (Ioi (t+1)) := by
    apply measure_congr
    filter_upwards [T.clean_full] with x hx
    exact propext ⟨fun m => m.1, fun m => ⟨m,hx ((show 0 < t+1 by linarith).trans m)⟩⟩
  rw [setLIntegral_const,v,Real.volume_Ioi,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sub_pos.mpr bad)).ne'] at lt
  exact lt_irrefl _ lt

public theorem colors (T : Tint P) :
    ∃ c, UnitPaid P c ∧ ∀ᵐ ω ∂P, ∀ i, Scaled T.clean i (T.μ ω i) (c ω) := by
  obtain ⟨c,hc,h⟩ := T.plus
  have e := T.evening hc h
  have d := T.fill hc ((e.and (gap_finite hc e)).mono fun _ b => b.1.close b.2)
  exact ⟨c,hc,ae_all_iff.mpr (by rintro (_|_) <;> assumption)⟩

end Tint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun
