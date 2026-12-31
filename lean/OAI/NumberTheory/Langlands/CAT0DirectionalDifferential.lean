module

public import OAI.NumberTheory.Langlands.CAT0TangentCone
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Directional differential

For functions Lipschitz near `o`, the ultralimit blowup defines a Lipschitz
function `geoDiff f o` on the tangent cone. When one-sided derivatives on
all segments exist, the differential is positively homogeneous and independent
of the ultrafilter. In particular this holds for concave such functions;
then the differential is itself concave.
-/

public section

open Filter Topology Set NNReal
namespace OAI.NumberTheory.Langlands

open Langlands
open Langlands.CATangent

variable {X : Type*} [MetricSpace X]

/-- `LocallyLipschitz` at one point, for real-valued functions. -/
@[expose] def LipschitzNear (f : X → ℝ) (o : X) : Prop :=
  ∃ K, ∃ s ∈ 𝓝 o, LipschitzOnWith K f s

/-- Lipschitz near `o`, with derivative along each chord out of `o`. -/
structure GeoDiffAt (f : X → ℝ) (o : X) : Prop where
  lipschitz : LipschitzNear f o
  deriv_exists : ∀ x, ∃ a, Tendsto (fun t ↦ (f (interp o x t) - f o) / t)
    (𝓝[>] 0) (𝓝 a)

variable {f g : X → ℝ} {o : X} {K : ℝ≥0} {s : Set X}

lemma LipschitzNear.add (hf : LipschitzNear f o) (hg : LipschitzNear g o) :
    LipschitzNear (fun x ↦ f x + g x) o := by
  obtain ⟨K,s,hs,hf⟩ := hf
  obtain ⟨L,t,ht,hg⟩ := hg
  refine ⟨K+L,s ∩ t,inter_mem hs ht,lipschitzOnWith_iff_dist_le_mul.mpr
    (fun x hx y hy ↦ ?_)⟩
  rw [Real.dist_eq, add_sub_add_comm, NNReal.coe_add, add_mul]
  exact (abs_add_le ..).trans (add_le_add (hf.dist_le_mul x hx.1 y hy.1)
    (hg.dist_le_mul x hx.2 y hy.2))

lemma LipschitzNear.const_mul (hf : LipschitzNear f o) (c : ℝ) :
    LipschitzNear (fun x ↦ c * f x) o := by
  obtain ⟨K,s,hs,hf⟩ := hf
  let d : ℝ≥0 := ⟨|c|,abs_nonneg _⟩
  refine ⟨d * K,s,hs,lipschitzOnWith_iff_dist_le_mul.mpr
    (fun x hx y hy ↦ ?_)⟩
  rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.dist_le_mul x hx y hy) (abs_nonneg _)

lemma GeoDiffAt.add (hf : GeoDiffAt f o) (hg : GeoDiffAt g o) :
    GeoDiffAt (fun x ↦ f x + g x) o := by
  refine ⟨hf.lipschitz.add hg.lipschitz, fun x ↦ ?_⟩
  obtain ⟨_,h⟩ := hf.deriv_exists x
  obtain ⟨_,h'⟩ := hg.deriv_exists x
  exact ⟨_, (h.add h').congr fun t ↦ by ring⟩

lemma GeoDiffAt.const_mul (hf : GeoDiffAt f o) (c : ℝ) :
    GeoDiffAt (fun x ↦ c * f x) o :=
  ⟨hf.lipschitz.const_mul c, fun x ↦ let ⟨_,h⟩ := hf.deriv_exists x
                        ⟨_, (h.const_mul c).congr fun t ↦ by ring⟩⟩

variable [CAT0 X] {p q : ℝ → X} {v w : CATangent o}

lemma CATangent.rep_tendsto (hp : UltraLimit.Represents p v.val) :
    Tendsto p CATangent.filter (𝓝 o) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun t : ℝ ↦ t) CATangent.filter (𝓝 0) :=
    filter_le.trans nhdsWithin_le_nhds
  have h := (rep_dist hp (rep_zero o)).mul ht
  rw [mul_zero] at h
  exact h.congr' (CATangent.pos.mono fun _ ht ↦ div_mul_cancel₀ _ ht.ne')

private lemma bound (hs : s ∈ 𝓝 o) (hf : LipschitzOnWith K f s)
    (hp : UltraLimit.Represents p v.val) (hq : UltraLimit.Represents q w.val) :
    ∀ᶠ t in CATangent.filter, dist ((f (p t) - f o)/t) ((f (q t) - f o)/t)
      ≤ K * (dist (p t) (q t) / t) := by
  filter_upwards [CATangent.pos, (rep_tendsto hp).eventually hs, (rep_tendsto hq).eventually hs]
    with t ht hx hy
  rw [Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos ht, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hf.dist_le_mul _ hx _ hy) ht.le

private lemma dist_le (hs : s ∈ 𝓝 o) (hf : LipschitzOnWith K f s)
    (hp : UltraLimit.Represents p v.val) (hq : UltraLimit.Represents q w.val)
    {a b : ℝ}
    (ha : Tendsto (fun t ↦ (f (p t) - f o)/t) CATangent.filter (𝓝 a))
    (hb : Tendsto (fun t ↦ (f (q t) - f o)/t) CATangent.filter (𝓝 b)) :
    dist a b ≤ K * dist v w :=
  le_of_tendsto_of_tendsto (ha.dist hb) ((rep_dist hp hq).const_mul _) (bound hs hf hp hq)

lemma LipschitzNear.ultra (hf : LipschitzNear f o) (hp : UltraLimit.Represents p v.val) :
    Tendsto (fun t ↦ (f (p t) - f o)/t) CATangent.filter (𝓝 (geoDiff f o v)) := by
  obtain ⟨K,s,hs,hf⟩ := hf
  obtain ⟨M,hM⟩ := exists_gt ((K:ℝ) * dist v 0)
  have lim {q} (hq : UltraLimit.Represents q v.val) :
      ∃ a, Tendsto (fun t ↦ (f (q t) - f o)/t) CATangent.filter (𝓝 a) := by
    have h : ∀ᶠ t in CATangent.filter, (f (q t) - f o)/t ∈ Icc (-M) M := by
      filter_upwards [bound hs hf hq (rep_zero o),
        ((rep_dist hq (rep_zero o)).const_mul _).eventually (ge_mem_nhds hM)] with t h ht
      rw [sub_self, zero_div, Real.dist_eq, sub_zero] at h
      exact abs_le.mp (h.trans ht)
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds
      (CATangent.filter.map fun t ↦ (f (q t) - f o)/t) (le_principal_iff.mpr h)
    exact ⟨a,ha⟩
  obtain ⟨a,ha⟩ := lim hp
  obtain ⟨b,hb⟩ := lim v.val.represents_rep
  have h : a = b := by simpa using dist_le hs hf hp v.val.represents_rep ha hb
  rwa [geoDiff, hb.limUnder_eq, ← h]

lemma LipschitzNear.canonical (hf : LipschitzNear f o) (v : CATangent o) :
    Tendsto (fun t ↦ (f (v.val.rep t) - f o)/t) CATangent.filter (𝓝 (geoDiff f o v)) :=
  hf.ultra v.val.represents_rep

lemma lipschitz_geoDiff (hs : s ∈ 𝓝 o) (hf : LipschitzOnWith K f s) :
    LipschitzWith K (geoDiff f o) :=
  have h : LipschitzNear f o := ⟨_,_,hs,hf⟩
  lipschitzWith_iff_dist_le_mul.mpr fun v w ↦ dist_le hs hf
    v.val.represents_rep w.val.represents_rep (h.canonical v) (h.canonical w)

lemma LipschitzNear.continuous_geoDiff (hf : LipschitzNear f o) :
    Continuous (geoDiff f o) :=
  let ⟨_,_,hs,h⟩ := hf; (lipschitz_geoDiff hs h).continuous

lemma LipschitzNear.zero (hf : LipschitzNear f o) : geoDiff f o 0 = 0 :=
  tendsto_nhds_unique (hf.ultra (rep_zero o)) (by simp)

lemma geoDiff_add (hf : LipschitzNear f o) (hg : LipschitzNear g o) (v : CATangent o) :
    geoDiff (fun x ↦ f x + g x) o v = geoDiff f o v + geoDiff g o v :=
  tendsto_nhds_unique ((hf.add hg).canonical v)
    (((hf.canonical v).add (hg.canonical v)).congr fun _ ↦ by ring)

lemma geoDiff_const_mul (hf : LipschitzNear f o) (c : ℝ) (v : CATangent o) :
    geoDiff (fun x ↦ c * f x) o v = c * geoDiff f o v :=
  tendsto_nhds_unique ((hf.const_mul c).canonical v)
    (((hf.canonical v).const_mul c).congr fun _ ↦ by ring)

lemma geoDiff_mono (hf : LipschitzNear f o) (hg : LipschitzNear g o)
    (h : ∀ᶠ x in 𝓝 o, f x - f o ≤ g x - g o) (v : CATangent o) :
    geoDiff f o v ≤ geoDiff g o v := by
  refine le_of_tendsto_of_tendsto (hf.canonical _) (hg.canonical _) ?_
  filter_upwards [CATangent.pos,(rep_tendsto v.val.represents_rep).eventually h] with t ht hfg
  exact div_le_div_of_nonneg_right hfg ht.le

lemma GeoConcaveOn.geoDiff (hc : GeoConcaveOn s f) (hs : s ∈ 𝓝 o)
    (hf : LipschitzNear f o) :
    GeoConcaveOn univ (geoDiff f o) := by
  refine ⟨fun _ _ _ _ _ _ _ ↦ trivial, fun v _ w _ a ha ha' ↦ ?_⟩
  have hp := v.val.represents_rep
  have hq := w.val.represents_rep
  refine le_of_tendsto_of_tendsto
    (((hf.ultra hp).const_mul _).add ((hf.ultra hq).const_mul _))
    (hf.ultra (rep_interp hp hq _)) ?_
  filter_upwards [CATangent.pos,(rep_tendsto hp).eventually hs,
    (rep_tendsto hq).eventually hs] with t ht hx hy
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ ht.le
  linear_combination hc.2 hx hy ha ha'

lemma GeoConcaveOn.support (hc : GeoConcaveOn s f) (ho : o ∈ s)
    (hf : LipschitzNear f o) {x : X} (hx : x ∈ s) :
    f x - f o ≤ Langlands.geoDiff f o (geoLog o x) := by
  refine ge_of_tendsto (hf.ultra (rep_geoLog o x)) (filter_le ?_)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  rw [le_div_iff₀ ht.1]
  linear_combination hc.2 ho hx ht.1.le ht.2

lemma GeoDiffAt.variation (hf : GeoDiffAt f o) (x : X) :
    Tendsto (fun t ↦ (f (interp o x t) - f o) / t)
      (𝓝[>] 0) (𝓝 (geoDiff f o (geoLog o x))) := by
  obtain ⟨a,ha⟩ := hf.deriv_exists x
  rwa [tendsto_nhds_unique (hf.lipschitz.ultra (rep_geoLog o x)) (ha.mono_left filter_le)]

private lemma tends_of_antitone {g : ℝ → ℝ} {a : ℝ}
    (h : Tendsto g CATangent.filter (𝓝 a))
    (mon : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ r, 0 < r → r ≤ t → g t ≤ g r) :
    Tendsto g (𝓝[>] 0) (𝓝 a) := by
  have hgood := eventually_pos.and mon
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨t,⟨ht,hm⟩,hbt⟩ := ((hgood.filter_mono filter_le).and
      (h.eventually (lt_mem_nhds hb))).exists
    filter_upwards [Ioc_mem_nhdsGT ht] with r hr
    exact hbt.trans_le (hm r hr.1 hr.2)
  · refine hgood.mono fun t ht ↦ lt_of_le_of_lt (ge_of_tendsto h (filter_le ?_)) hb
    filter_upwards [Ioc_mem_nhdsGT ht.1] with r hr
    exact ht.2 r hr.1 hr.2

lemma GeoConcaveOn.geoDiffAt (hc : GeoConcaveOn s f) (hs : s ∈ 𝓝 o)
    (hf : LipschitzNear f o) : GeoDiffAt f o := by
  refine ⟨hf, fun x ↦ ⟨_, tends_of_antitone (hf.ultra (rep_geoLog o x)) ?_⟩⟩
  have h : Tendsto (interp o x) (𝓝[>] 0) (𝓝 o) := by
    simpa using (tendsto_const_nhds (x := o)).interp (tendsto_const_nhds (x := x))
      (show Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,h.eventually hs] with t ht hx r hr hrt
  have h0 := div_nonneg hr.le ht.1.le
  have h1 := (div_le_one ht.1).mpr hrt
  have hm := hc.2 (mem_of_mem_nhds hs) hx h0 h1
  rw [interp_interp_left _ _ ht.1.le ht.2 h0 h1, div_mul_cancel₀ _ ht.1.ne'] at hm
  rw [le_div_iff₀ hr]
  linear_combination hm

lemma GeoDiffAt.dilate_log (hf : GeoDiffAt f o) (x : X) {a : ℝ} (ha : 0 ≤ a) :
    geoDiff f o (dilate a (geoLog o x)) = a * geoDiff f o (geoLog o x) := by
  rcases ha.eq_or_lt with rfl|ha
  · simp [hf.lipschitz.zero]
  rw [← chord_eq]
  refine tendsto_nhds_unique (hf.lipschitz.ultra (rep_chord o x a))
    (((((hf.variation x).comp (tendsto_mul_pos ha)).const_mul a).mono_left filter_le).congr' ?_)
  filter_upwards [CATangent.pos] with t ht
  dsimp
  field_simp

lemma GeoDiffAt.dilate (hf : GeoDiffAt f o) (v : CATangent o) {a : ℝ} (ha : 0 ≤ a) :
    geoDiff f o (Langlands.dilate a v) = a * geoDiff f o v := by
  refine CATangent.induction_geoLog
    (P := fun v ↦ geoDiff f o (Langlands.dilate a v) = a * geoDiff f o v) v ?_ (fun x b hb ↦ ?_)
  · have := hf.lipschitz.continuous_geoDiff
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [dilate_dilate _ ha hb, hf.dilate_log _ (mul_nonneg ha hb), hf.dilate_log _ hb, mul_assoc]

lemma GeoDiffAt.eq_of_variation (hf : GeoDiffAt f o) {F : CATangent o → ℝ}
    (hc : Continuous F) (hd : ∀ v a, 0 ≤ a → F (Langlands.dilate a v) = a * F v)
    (hv : ∀ x, Tendsto (fun t ↦ (f (interp o x t) - f o) / t)
      (𝓝[>] 0) (𝓝 (F (geoLog o x))))
    (v : CATangent o) : geoDiff f o v = F v := by
  refine induction_geoLog (P := fun v ↦ geoDiff f o v = F v) v
    (isClosed_eq hf.lipschitz.continuous_geoDiff hc) (fun x a ha ↦ ?_)
  rw [hf.dilate _ ha, hd _ _ ha, tendsto_nhds_unique (hf.variation x) (hv x)]

lemma GeoDiffAt.eq_pairing (hf : GeoDiffAt f o) (u : CATangent o)
    (hv : ∀ x, Tendsto (fun t ↦ (f (interp o x t) - f o) / t)
      (𝓝[>] 0) (𝓝 (pairing u (geoLog o x))))
    (v : CATangent o) : geoDiff f o v = pairing u v :=
  hf.eq_of_variation (continuous_const.pairing continuous_id')
    (fun _ _ ha ↦ pairing_dilate_right _ _ ha) hv v

end OAI.NumberTheory.Langlands
