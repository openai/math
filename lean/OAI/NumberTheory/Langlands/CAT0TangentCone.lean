module

public import OAI.NumberTheory.Langlands.TangentDefs
public import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.UltraCAT0
import OAI.NumberTheory.Langlands.UltraLimit.UltraComplete
import OAI.NumberTheory.Langlands.CAT0Completion
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp

/-!
# The completed tangent cone

Chord velocities, logarithm, and convergence of difference quotients of distances.
-/

public section
open Filter Topology Set
namespace OAI.NumberTheory.Langlands

variable {X : Type*} [MetricSpace X] {o x y : X} {a b t : ℝ}

@[simp] lemma geoLog_self (o : X) : geoLog o o = 0 := rfl

namespace CATangent

open Langlands

lemma filter_le : (filter : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _

lemma eventually_pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin

lemma pos : ∀ᶠ t in filter, (0:ℝ) < t := filter_le eventually_pos

lemma small (a : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), a*t ≤ 1 := by
  have h : Tendsto (fun t ↦ a*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul a
  exact h.eventually (ge_mem_nhds zero_lt_one)

lemma scale_mul (ht : 0 < t) (x : ℝ) : (scale t : ℝ) * x = x / t := by
  rw [scale, Real.coe_toNNReal _ (inv_nonneg.mpr ht.le), div_eq_inv_mul]

instance (o : X) : CompleteSpace (CATangent o) := by
  have hci : ∃ g : ℝ → ℕ, Tendsto g filter atTop := by
    choose g hg using fun t : ℝ ↦ exists_nat_gt t⁻¹
    refine ⟨g, tendsto_atTop.2 fun n ↦ ?_⟩
    filter_upwards [(tendsto_inv_nhdsGT_zero.mono_left filter_le).eventually
      (eventually_ge_atTop (n:ℝ))] with t ht
    exact_mod_cast ht.trans (hg t).le
  have : CompleteSpace (Ambient o) := UltraLimit.completeSpace_of_ci hci
  exact (show IsClosed (carrier o) from isClosed_closure).isComplete.completeSpace_coe

lemma isometry_val : Isometry (val (o := o)) := isometry_subtype_coe

lemma val_dist (u v : CATangent o) : dist u.val v.val = dist u v := rfl

lemma dense_chord (o : X) : DenseRange (fun p : X × ℝ ↦ chord o p.1 p.2) := by
  intro v
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨_, ⟨p,rfl⟩,hp⟩ := Metric.mem_closure_iff.mp v.2 ε hε
  exact ⟨_, ⟨p,rfl⟩,hp⟩

lemma rep_dist {u v : CATangent o} {f g : ℝ → X}
    (hu : UltraLimit.Represents f u.val) (hv : UltraLimit.Represents g v.val) :
    Tendsto (fun t ↦ dist (f t) (g t) / t) filter (𝓝 (dist u v)) :=
  (hu.tendsto_dist hv).congr' (pos.mono fun _ ht ↦ scale_mul ht _)

variable [CAT0 X]

lemma rep_chord (o x : X) (a : ℝ) :
    UltraLimit.Represents (fun t ↦ interp o x (a*t)) (chord o x a).val := by
  refine Classical.epsilon_spec ⟨_,UltraLimit.represents_mk _ ?_⟩
  rcases le_total 0 a with ha | ha
  · refine ⟨a * dist o x, ?_⟩
    filter_upwards [pos, (small a).filter_mono filter_le] with t ht ht'
    rw [dist_interp_left _ _ (mul_nonneg ha ht.le) ht', scale_mul ht, div_le_iff₀ ht]
    exact le_of_eq (by ring)
  · refine ⟨0, pos.mono fun t ht ↦ ?_⟩
    simp [interp_of_nonpos _ _ (mul_nonpos_of_nonpos_of_nonneg ha ht.le)]

lemma rep_geoLog (o x : X) : UltraLimit.Represents (interp o x) (geoLog o x).val := by
  simpa only [one_mul, geoLog] using rep_chord o x 1

lemma rep_zero (o : X) :
    UltraLimit.Represents (fun _ ↦ o) (0 : CATangent o).val :=
  (rep_geoLog o o).congr (Eventually.of_forall fun _ ↦ interp_self ..)

private lemma interp_margin (o x : X) (ht : t ≤ 1) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    interp o (interp o x t) s = interp o x (s*t) := by
  rcases le_total 0 t with h|h
  · exact interp_interp_left _ _ h ht hs hs'
  · rw [interp_of_nonpos _ _ h, interp_self,
      interp_of_nonpos _ _ (mul_nonpos_of_nonneg_of_nonpos hs h)]

private lemma ratio_mono (o x y : X) {s : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ha : a*t ≤ 1) (hb : b*t ≤ 1) :
    dist (interp o x (a*s)) (interp o y (b*s)) / s ≤
    dist (interp o x (a*t)) (interp o y (b*t)) / t := by
  have ht := hs.trans_le hst
  have h0 := div_nonneg hs.le ht.le
  have h1 := (div_le_one ht).mpr hst
  have h := dist_interp_interp_le o (interp o x (a*t)) o (interp o y (b*t)) h0 h1
  have eq (a : ℝ) : s/t*(a*t) = a*s := by field_simp
  rw [interp_margin _ _ ha h0 h1, interp_margin _ _ hb h0 h1, eq, eq,
    dist_self, mul_zero, zero_add] at h
  exact (div_le_iff₀ hs).mpr (h.trans (le_of_eq (by ring)))

lemma chord_dist_le (o x y : X) (ht : 0 < t) (ha : a*t ≤ 1) (hb : b*t ≤ 1) :
    dist (chord o x a) (chord o y b) ≤
      dist (interp o x (a*t)) (interp o y (b*t)) / t :=
  le_of_tendsto (rep_dist (rep_chord o x a) (rep_chord o y b))
    ((show ∀ᶠ s in (filter : Filter ℝ), s ∈ Ioc 0 t from filter_le (Ioc_mem_nhdsGT ht)).mono
      fun _ hs ↦ ratio_mono _ _ _ hs.1 hs.2 ha hb)

lemma chord_dist_limit (o x y : X) (a b : ℝ) :
    Tendsto (fun t ↦ dist (interp o x (a*t)) (interp o y (b*t)) / t)
      (𝓝[>] 0) (𝓝 (dist (chord o x a) (chord o y b))) := by
  have hsv := (eventually_pos.and (small a)).and (small b)
  refine tendsto_order.2 ⟨fun z hz ↦ hsv.mono fun t ht ↦
    hz.trans_le (chord_dist_le _ _ _ ht.1.1 ht.1.2 ht.2), fun z hz ↦ ?_⟩
  obtain ⟨t, ⟨⟨ht,ha⟩,hb⟩, h⟩ := ((hsv.filter_mono filter_le).and
    ((rep_dist (rep_chord o x a) (rep_chord o y b)).eventually (gt_mem_nhds hz))).exists
  filter_upwards [Ioc_mem_nhdsGT ht] with s hs
  exact (ratio_mono _ _ _ hs.1 hs.2 ha hb).trans_lt h

/-- The closure of chord velocities contains their interpolants: rescale the
interpolation at positive time as a new chord. The robust comparison bound gives
the desired approximation as time decreases to zero. -/
private lemma chord_interp_mem (o x y : X) (a b : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp (chord o x a).val (chord o y b).val t ∈ carrier o := by
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  let d := dist (chord o x a) (chord o y b)
  have h0 : t*(1-t) * (d^2 - d^2) < ε^2 := by simpa using pow_pos hε 2
  have h := ((((chord_dist_limit o x y a b).pow 2).sub_const _).const_mul _).eventually
    (gt_mem_nhds h0)
  obtain ⟨s, ⟨⟨hs, ha⟩, hb⟩, he⟩ :=
    (((eventually_pos.and (small a)).and (small b)).and h).exists
  let z := interp (interp o x (a*s)) (interp o y (b*s)) t
  have h1 := inv_mul_cancel₀ hs.ne'
  refine ⟨(chord o z s⁻¹).val, ⟨(z,s⁻¹),rfl⟩, ?_⟩
  rw [dist_comm]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le
    ((dist_interp_sq_le_of_le ht ht' ?_ ?_).trans_lt he)
  · rw [val_dist]
    apply (chord_dist_le o z x hs h1.le ha).trans
    rw [h1, interp_one, dist_interp_left _ _ ht ht', mul_div_assoc]
  · rw [val_dist]
    apply (chord_dist_le o z y hs h1.le hb).trans
    rw [h1, interp_one, dist_interp_right _ _ ht ht', mul_div_assoc]

instance (o : X) : CAT0 (CATangent o) where
  comparison u v t ht ht' := by
    have h : interp u.val v.val t ∈ carrier o := by
      refine (dense_chord o).induction_on₂ ?_ (fun p q ↦ chord_interp_mem _ _ _ _ _ ht ht') u v
      exact (show IsClosed (carrier o) from isClosed_closure).preimage
        ((isometry_val.continuous.comp continuous_fst).interp
          (isometry_val.continuous.comp continuous_snd) continuous_const)
    exact ⟨⟨_,h⟩, fun w ↦ dist_interp_sq_le _ _ w.val ht ht'⟩

lemma rep_interp {u v : CATangent o} {f g : ℝ → X}
    (hu : UltraLimit.Represents f u.val) (hv : UltraLimit.Represents g v.val) (t : ℝ) :
    UltraLimit.Represents (fun s ↦ interp (f s) (g s) t) (interp u v t).val := by
  rw [isometry_val.interp]
  exact hu.interp hv tendsto_const_nhds

lemma interp_chord_zero (o x : X) (a : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp 0 (chord o x a) t = chord o x (t*a) := by
  refine isometry_val.injective (((rep_interp (rep_zero o) (rep_chord o x a) t).congr ?_).unique
    (rep_chord _ _ _))
  filter_upwards [(small a).filter_mono filter_le] with s hs
  rw [mul_assoc]
  exact interp_margin _ _ hs ht ht'

lemma chord_nonpos (o x : X) (ha : a ≤ 0) : chord o x a = 0 :=
  isometry_val.injective (((rep_chord o x a).congr (pos.mono fun _ hs ↦
    interp_of_nonpos _ _ (mul_nonpos_of_nonpos_of_nonneg ha hs.le))).unique (rep_zero o))

lemma tendsto_mul_pos (ht : 0 < t) : Tendsto (fun s ↦ t*s) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    simpa using (show Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul t,
    eventually_pos.mono fun _ hs ↦ mul_pos ht hs⟩

lemma dist_chord_mul (o x y : X) (a b : ℝ) (ht : 0 ≤ t) :
    dist (chord o x (t*a)) (chord o y (t*b)) = t * dist (chord o x a) (chord o y b) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [chord_nonpos _ _ le_rfl]
  refine tendsto_nhds_unique (chord_dist_limit _ _ _ _ _)
    ((((chord_dist_limit o x y a b).comp (tendsto_mul_pos ht)).const_mul t).congr' ?_)
  filter_upwards [eventually_pos] with s hs
  simp only [Function.comp_apply, mul_assoc, mul_left_comm a t, mul_left_comm b t]
  field_simp

lemma chord_self (o : X) (a : ℝ) : chord o o a = 0 :=
  isometry_val.injective (((rep_chord o o a).congr (Eventually.of_forall fun _ ↦
    interp_self _ _)).unique (rep_zero o))

lemma chord_radial (o x : X) (a : ℝ) (ht : 0 ≤ t) :
    IsRadialPoint (chord o x a) t (chord o x (t*a)) := by
  have h : dist (chord o x (t*a)) 0 = t * dist (chord o x a) 0 := by
    simpa only [chord_self] using dist_chord_mul o x o a 1 ht
  refine ⟨h,?_⟩
  rcases le_or_gt t 1 with ht'|ht'
  · rw [← interp_chord_zero _ _ _ ht ht', dist_interp_right _ _ ht ht', dist_comm,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht')]
  · have hs := inv_nonneg.mpr ht
    have hs' := inv_le_one_of_one_le₀ ht'.le
    have he := interp_chord_zero o x (t*a) hs hs'
    have ht0 : t ≠ 0 := by linarith
    rw [inv_mul_cancel_left₀ ht0] at he
    nth_rw 1 [← he]
    rw [dist_comm, dist_interp_right _ _ hs hs', dist_comm, h,
      abs_of_nonneg (sub_nonneg.mpr ht'.le), sub_mul 1, inv_mul_cancel_left₀ ht0]
    ring

instance (o : X) : CAT0Cone (CATangent o) := by
  refine CAT0Cone.of_dense (dense_chord o) (fun p q t ht ht' ↦ ?_)
    (fun p t ht ↦ ⟨_,chord_radial _ _ _ ht⟩)
  rw [interp_chord_zero _ _ _ ht ht', interp_chord_zero _ _ _ ht ht',
    dist_chord_mul _ _ _ _ _ ht]

lemma dilate_chord (o x : X) (a : ℝ) (ht : 0 ≤ t) :
    dilate t (chord o x a) = chord o x (t*a) :=
  ((chord_radial o x a ht).eq ht).symm

lemma chord_eq (o x : X) (a : ℝ) : chord o x a = dilate a (geoLog o x) := by
  rcases le_total 0 a with h|h
  · rw [geoLog, dilate_chord _ _ _ h, mul_one]
  · rw [chord_nonpos _ _ h, ← dilate_clamp, max_eq_right h, zero_dilate]

end CATangent

open CATangent

variable [CAT0 X]

lemma dist_geoLog_zero (o x : X) : dist (geoLog o x) 0 = dist o x := by
  refine tendsto_nhds_unique (rep_dist (rep_geoLog o x) (rep_zero o))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [(show ∀ᶠ t in (CATangent.filter : Filter ℝ), t ∈ Ioc (0:ℝ) 1
    from filter_le (Ioc_mem_nhdsGT zero_lt_one))] with t ht
  rw [dist_interp_left _ _ ht.1.le ht.2, mul_div_cancel_left₀ _ ht.1.ne']

lemma dist_geoLog_le (o x y : X) : dist (geoLog o x) (geoLog o y) ≤ dist x y := by
  simpa [geoLog] using chord_dist_le o x y zero_lt_one (a := 1) (b := 1) (by norm_num) (by norm_num)

lemma lipschitz_geoLog (o : X) : LipschitzWith 1 (geoLog o) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by simpa using dist_geoLog_le o x y

lemma geoLog_interp (o x : X) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    geoLog o (interp o x t) = dilate t (geoLog o x) := by
  rw [← interp_zero_left _ ht ht']
  apply eq_interp ht ht'
  · rw [dist_geoLog_zero, dist_comm, dist_interp_left _ _ ht ht', dist_comm 0,
      dist_geoLog_zero]
  · rw [dist_comm 0, dist_geoLog_zero, ← dist_interp_right _ _ ht ht']
    exact dist_geoLog_le ..

lemma tendsto_dist_geoLog (o x y : X) :
    Tendsto (fun t ↦ dist (interp o x t) (interp o y t) / t)
      (𝓝[>] 0) (𝓝 (dist (geoLog o x) (geoLog o y))) := by
  simpa [geoLog] using chord_dist_limit o x y 1 1

lemma dense_geoLog (o : X) :
    DenseRange (fun p : X × ℝ ↦ dilate p.2 (geoLog o p.1)) := by
  simpa only [chord_eq] using dense_chord o

lemma CATangent.induction_geoLog {P : CATangent o → Prop} (v : CATangent o)
    (hc : IsClosed {w | P w}) (h : ∀ x a, 0 ≤ a → P (dilate a (geoLog o x))) : P v := by
  refine (dense_geoLog o).induction_on v hc fun p ↦ ?_
  rw [← dilate_clamp]
  exact h _ _ (le_max_right ..)

end OAI.NumberTheory.Langlands
