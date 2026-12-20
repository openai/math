module

public import OAI.NumberTheory.HeckeWeil.AR.Sun

/-!
# Rays and motion towards a ray

Flow toward a direction from any start. `tendsto_flow` establishes
existence by chord approximation: two large tip times, reinterpolate
the longer at the shorter one's tip time, use bounded separation there
and scale down. Thus each trajectory is a ray, the unique ray from
that start at bounded distance from the given ray. In a cone this is
just cone addition.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

/-- Ratio of times, clipped. -/
def fraction (s t : ℝ) : I := Set.projIcc _ _ zero_le_one (s / t)

lemma fraction_eq {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (fraction s t : ℝ) = s / t := by
  rw [fraction, Set.projIcc_of_mem _ (show s / t ∈ Set.Icc (0 : ℝ) 1 from
    ⟨div_nonneg hs (hs.trans hst), div_le_one_of_le₀ hst (hs.trans hst)⟩)]

lemma fraction_mul {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (fraction s t : ℝ) * t = s := by
  rcases (hs.trans hst).eq_or_lt with h | h
  · subst t; simp [hs.antisymm' hst]
  rw [fraction_eq hs hst, div_mul_cancel₀ _ h.ne']

lemma fraction_nonpos {s t : ℝ} (hs : s ≤ 0) (ht : 0 ≤ t) :
    fraction s t = 0 :=
  Set.projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg hs ht)

lemma fraction_trans {r s t : ℝ} (hs : 0 < s) (hrs : r ≤ s) (hst : s ≤ t) :
    fraction r t = fraction s t * fraction r s := by
  rcases le_total 0 r with hr | hr
  · apply Subtype.ext
    change (fraction r t : ℝ) = (fraction s t : ℝ) * (fraction r s : ℝ)
    rw [fraction_eq hr (hrs.trans hst), fraction_eq hs.le hst, fraction_eq hr hrs]
    have ht := hs.trans_le hst
    field_simp
  · rw [fraction_nonpos hr (hs.le.trans hst), fraction_nonpos hr hs.le, mul_zero]

lemma tendsto_fraction (s : ℝ) :
    Tendsto (fun t => (fraction s t : ℝ)) atTop (𝓝 0) := by
  rcases le_total 0 s with hs | hs
  · exact (tendsto_const_nhds.div_atTop tendsto_id).congr'
      ((eventually_ge_atTop s).mono fun _ ht => (fraction_eq hs ht).symm)
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
    simp [fraction_nonpos hs ht]

section
variable {X : Type*} [Cat X] {p : ℝ → X} {s t : ℝ}

lemma isRay_of_dist {X : Type*} [MetricSpace X] {p : ℝ → X} {v : ℝ}
    (h : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → dist (p s) (p t) = |s - t| * v) :
    IsRay p := by
  intro s t hs ht
  rw [h hs ht, h le_rfl zero_le_one]
  simp

lemma IsRay.chord (hp : IsRay p) (hs : 0 ≤ s) (ht : 0 ≤ t) (u : I) :
    chord (p s) (p t) u = p ((1 - (u : ℝ)) * s + u * t) := by
  have hu := sub_nonneg.mpr u.property.2
  have hn : 0 ≤ (1 - (u : ℝ)) * s + u * t := add_nonneg (mul_nonneg hu hs)
    (mul_nonneg u.property.1 ht)
  symm
  apply eq_chord
  · rw [hp hn hs, hp hs ht, show (1 - (u : ℝ)) * s + u * t - s = u * (t - s) by ring,
      abs_mul, abs_of_nonneg u.property.1, abs_sub_comm t s, mul_assoc]
  · rw [hp hn ht, hp hs ht, show (1 - (u : ℝ)) * s + u * t - t = (1 - (u : ℝ)) * (s - t) by ring,
      abs_mul, abs_of_nonneg hu, mul_assoc]

lemma IsRay.chord_fraction (hp : IsRay p) (hs : 0 ≤ s) (hst : s ≤ t) :
    AR.chord (p 0) (p t) (fraction s t) = p s := by
  rw [hp.chord le_rfl (hs.trans hst), mul_zero, zero_add, fraction_mul hs hst]

lemma IsRay.add (hp : IsRay p) (hs : 0 ≤ s) : IsRay (fun t => p (s + t)) :=
  isRay_of_dist (v := dist (p 0) (p 1)) fun _ _ ht hu => by
    rw [hp (add_nonneg hs ht) (add_nonneg hs hu), add_sub_add_left_eq_sub]

lemma dist_chord_base_le (x y z : X) (u : I) :
    dist (chord x z u) (chord y z u) ≤ dist x y :=
  (dist_chord_le ..).trans (by
    rw [dist_self, mul_zero, add_zero]
    exact mul_le_of_le_one_left dist_nonneg (sub_le_self _ u.property.1))

variable (D : Tits X)

namespace Tits

@[simp] lemma at_zero : D 0 = 0 := D.nonpos le_rfl

lemma dist_apply (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (D s) (D t) = |s - t| * size (D 1) := by
  rw [D.isRay hs ht, D.at_zero, dist_origin_left]

lemma size_apply (ht : 0 ≤ t) : size (D t) = t * size (D 1) := by
  simpa [abs_of_nonneg ht, size] using D.dist_apply ht le_rfl

lemma chord_fraction (hs : 0 ≤ s) (hst : s ≤ t) :
    chord 0 (D t) (fraction s t) = D s := by
  simpa only [D.at_zero] using D.isRay.chord_fraction hs hst

lemma tendsto_dist_div (x : X) :
    Tendsto (fun t => dist x (D t) / t) atTop (𝓝 (size (D 1))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    ((tendsto_const_nhds (x := size x)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.dist_eq, div_sub' ht.ne', abs_div, abs_of_pos ht,
    ← D.size_apply ht.le, ← dist_origin_left]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le ..) ht.le

end Tits

lemma tendsto_flow (x : X) (s : ℝ) :
    Tendsto (fun t => chord x (D t) (fraction s t)) atTop (𝓝 (flow D x s)) := by
  apply tendsto_nhds_limUnder
  rcases le_total s 0 with hs | hs
  · refine ⟨x, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [fraction_nonpos hs ht, chord_zero]
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨t, ht, he⟩ := ((eventually_gt_atTop s).and
    (((tendsto_fraction s).mul_const (size x)).eventually_lt_const (by simpa using hε))).exists
  refine ⟨t, fun u hu => ?_⟩
  have hh := fraction_trans (hs.trans_lt ht) ht.le hu
  rw [hh, ← chord_chord_tip, ← D.chord_fraction (hs.trans ht.le) hu]
  exact (dist_chord_tip ..).trans_lt ((mul_le_mul_of_nonneg_left
    (dist_chord_base_le ..) (fraction s t).property.1).trans_lt he)

lemma flow_nonpos (x : X) (hs : s ≤ 0) : flow D x s = x := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_flow D x s) tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [fraction_nonpos hs ht, chord_zero]

@[simp] lemma flow_time_zero (x : X) : flow D x 0 = x := flow_nonpos _ _ le_rfl

@[simp] lemma flow_zero (s : ℝ) : flow D 0 s = D s := by
  rcases le_total s 0 with hs | hs
  · rw [flow_nonpos _ _ hs, D.nonpos hs]
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_flow ..) tendsto_const_nhds
    ((eventually_ge_atTop s).mono fun _ ht => D.chord_fraction hs ht)

lemma dist_flow_le (x y : X) (s : ℝ) :
    dist (flow D x s) (flow D y s) ≤ dist x y :=
  le_of_tendsto' ((tendsto_flow ..).dist (tendsto_flow ..)) fun _ => dist_chord_base_le ..

lemma dist_flow_apply (x : X) (s : ℝ) : dist (flow D x s) (D s) ≤ size x := by
  simpa [size] using dist_flow_le D x 0 s

lemma dist_flow_time (x : X) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (flow D x s) (flow D x t) = |s - t| * size (D 1) := by
  apply tendsto_nhds_unique_of_eventuallyEq ((tendsto_flow ..).dist (tendsto_flow ..))
    ((D.tendsto_dist_div x).const_mul |s - t|)
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop t] with u hsu htu
  rw [dist_chord_time, Subtype.dist_eq, Real.dist_eq, fraction_eq hs hsu, fraction_eq ht htu,
    ← sub_div, abs_div, abs_of_nonneg (hs.trans hsu)]
  ring

lemma dist_flow_self (x : X) (ht : 0 ≤ t) :
    dist (flow D x t) x = t * size (D 1) := by
  simpa [abs_of_nonneg ht] using dist_flow_time D x ht le_rfl

lemma flow_ray (x : X) : IsRay (flow D x) := isRay_of_dist fun _ _ => dist_flow_time D x

lemma dist_flow_chord (x : X) (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (flow D x s) (chord x (D t) (fraction s t)) ≤ s / t * size x := by
  rw [← (flow_ray D x).chord_fraction hs hst, flow_time_zero,
    ← fraction_eq hs hst]
  exact (dist_chord_tip ..).trans
    (mul_le_mul_of_nonneg_left (dist_flow_apply ..) (fraction s t).property.1)

lemma IsRay.eq_flow (hp : IsRay p) {C : ℝ}
    (h : ∀ᶠ t in atTop, dist (p t) (D t) ≤ C) (hs : 0 ≤ s) :
    p s = flow D (p 0) s := by
  apply dist_le_zero.mp
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (tendsto_flow ..))
    (zero_mul C ▸ (tendsto_fraction s).mul_const C) ?_
  filter_upwards [eventually_ge_atTop s, h] with t ht ht'
  rw [← hp.chord_fraction hs ht]
  exact (dist_chord_tip ..).trans (mul_le_mul_of_nonneg_left ht' (fraction s t).property.1)

lemma flow_add (x : X) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow D x (s + t) = flow D (flow D x s) t := by
  have hp := (flow_ray D x).add hs
  have h := hp.eq_flow D (C := |s| * size (D 1) + size x) ?_ ht
  · simpa using h
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    apply (dist_triangle _ (flow D x u) _).trans
    rw [dist_flow_time D x (add_nonneg hs hu) hu, add_sub_cancel_right]
    exact add_le_add le_rfl (dist_flow_apply ..)

lemma flow_apply (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow D (D s) t = D (s + t) := by
  simpa using (flow_add D 0 hs ht).symm

end

lemma flow_mono {X : Type*} [WBT X] (D : Tits X) (s : ℝ) :
    Monotone (fun x => flow D x s) :=
  fun _ _ h => le_of_tendsto_of_tendsto' (tendsto_flow ..) (tendsto_flow ..)
    fun _ => chord_mono h le_rfl _

lemma flow_shift {X : Type*} [Axial X] (D : Tits X) (x : X) (a s : ℝ) :
    flow D (shift x a) s = shift (flow D x s) a := by
  have h := (tendsto_flow D x s).shift
    ((tendsto_fraction s).const_sub 1 |>.mul_const a)
  rw [sub_zero, one_mul] at h
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_flow D (shift x a) s) h
  exact .of_forall fun t => by simpa using chord_shift x (D t) a 0 (fraction s t)

section
variable {X : Type*} [Cone X] (D : Tits X)

lemma Tits.as_dil (s : ℝ) : D s = dil s (D 1) := by
  rcases le_total s 0 with hs | hs
  · rw [D.nonpos hs, dil_nonpos hs]
  rcases le_total s 1 with h | h
  · rw [← D.chord_fraction hs h, chord_zero_left, fraction_eq hs h, div_one]
  · rw [← D.chord_fraction zero_le_one h, chord_zero_left, fraction_eq zero_le_one h,
      one_div, dil_inv_dil (zero_lt_one.trans_le h)]

lemma flow_eq_cadd (x : X) (s : ℝ) : flow D x s = cadd x (D s) := by
  rcases le_total s 0 with hs | hs
  · rw [flow_nonpos D x hs, D.nonpos hs, cadd_zero]
  have h := ((tendsto_fraction s).const_sub 1).dil (tendsto_const_nhds (x := x))
  rw [sub_zero, dil_one] at h
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_flow ..) (h.cadd tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [chord_eq_cadd, ← D.chord_fraction hs ht, chord_zero_left]

lemma dil_flow {r} (hr : 0 ≤ r) (x : X) {s} (hs : 0 ≤ s) :
    dil r (flow D x s) = flow D (dil r x) (r * s) := by
  rw [flow_eq_cadd, flow_eq_cadd, dil_cadd, D.as_dil (r * s), dil_mul hr hs, D.as_dil s]

end

end OAI.NumberTheory.HeckeWeil.AR
