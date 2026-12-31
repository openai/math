module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer.TransferPassage
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.ScriModelNormal

/-!
# How arrivals pass to outgoing coordinates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer.Passage

set_option autoImplicit false
noncomputable section
@[expose] public section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Kerr
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Path transition and horizon barrier

Causal paths that end in the exterior in the ingoing cylinder stay there;
likewise those starting there in the outgoing cylinder. Indeed on exterior
pieces both time coordinates are monotone, while approaching the horizon
with one time coordinate bounded forces the other to diverge.
-/

section

variable (d : Passage)

abbrev left : Cyl := ⟨Model.g d.p, wallX, univ⟩
abbrev right : Cyl := d.σ.cyl d.p'

lemma good : d.right.Good 2 2 := d.σ.good d.hp'

structure Ready : Prop where
  good : d.left.Good 6 100
  wall : d.h < wallX

private lemma barrier {α : Type} [TopologicalSpace α] [ConditionallyCompleteLinearOrder α]
    [OrderTopology α] [DenselyOrdered α] {a b : α}
    {f : α → ℝ} (hf : ContinuousOn f (Icc a b)) (ha : f a < d.h) (B : ℝ)
    (hb : ∀ t ∈ Icc a b, (∀ u ∈ Icc a t, f u < d.h) → d.T (f t) ≤ B) :
    ∀ t ∈ Icc a b, f t < d.h := by
  obtain ⟨r, ⟨hra, hr⟩, hr'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ha)).and
    (d.tendsto_T.eventually (eventually_gt_atTop B))).exists
  have hclosed : IsClosed ((f ⁻¹' Iic r) ∩ Icc a b) := by
    rw [inter_comm]; exact hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  intro t ht
  refine lt_of_le_of_lt
    (hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hra.le ?_ ht) hr
  intro s hs hs'
  have hs0 := Ico_subset_Icc_self hs
  have h : f s < r := (show f s ≤ r from hs' ⟨hs.1, le_rfl⟩).lt_of_ne fun e =>
    (hb s hs0 (fun _ h => lt_of_le_of_lt (hs' h) hr)).not_gt (e.symm ▸ hr')
  exact (hf s hs0).tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem hs)) (Iic_mem_nhds h)

private lemma barrier' {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (ha : f b < d.h) (B : ℝ)
    (hb : ∀ t ∈ Icc a b, (∀ u ∈ Icc t b, f u < d.h) → d.T (f t) ≤ B) :
    ∀ t ∈ Icc a b, f t < d.h := by
  intro t ht
  refine d.barrier (a := OrderDual.toDual b) (b := OrderDual.toDual a)
    (f := fun x => f (OrderDual.ofDual x)) ?_ ha B
    (fun s hs h => hb _ ⟨hs.2, hs.1⟩ (fun _ hu => h _ ⟨hu.2, hu.1⟩))
    (OrderDual.toDual t) ⟨ht.2, ht.1⟩
  rw [Icc_toDual]
  exact hf

variable {z : V 4}

lemma left_mem (hd : d.Ready) (hz : Ext d.p z) : z ∈ d.left.dom :=
  ⟨mem_univ _, hz.1, (hz.2.trans hd.wall).le⟩

lemma right_mem (hz : Ext d.p' z) : z ∈ d.right.dom :=
  ⟨mem_univ _, hz.1, (hz.2.trans (Gauge.plus_lt_width d.hp')).le⟩

variable [Lor.PathCalc] {f : ℝ → V 4} {I : Set ℝ}

lemma path_out (hc : d.left.lor.CausalOn f I)
    (he : ∀ t ∈ I, Ext d.p (f t)) :
    d.right.lor.CausalOn (d.out ∘ f) I := by
  apply hc.map (fun _ ht => cdAt_flat_iff.mpr (d.cd_out (he _ ht)))
  intro t ht v hv
  rw [jac_flat_mulVec]
  exact (d.causal_out (he _ ht) v).mpr hv

lemma path_back (hc : d.right.lor.CausalOn f I)
    (he : ∀ t ∈ I, Ext d.p' (f t)) :
    d.left.lor.CausalOn (d.back ∘ f) I := by
  apply hc.map (fun _ ht => cdAt_flat_iff.mpr (d.cd_back (he _ ht)))
  intro t ht v hv
  rw [jac_flat_mulVec]
  exact (d.causal_back (he _ ht) v).mpr hv

variable [Cyl.API] (hd : d.Ready) {a b : ℝ}
include hd

lemma stays_left (hc : d.left.lor.CausalOn f (Icc a b))
    (hm : MapsTo f (Icc a b) d.left.dom) (hb : Ext d.p (f b)) :
    ∀ t ∈ Icc a b, Ext d.p (f t) := by
  intro t ht
  refine ⟨(hm ht).2.1, d.barrier' (continuous_x.comp_continuousOn hc.continuousOn) hb.2
    (d.out (f b) 0 - f a 0 / d.m) ?_ t ht⟩
  intro s hs h
  have hs₁ := hd.good.causal_time (hc.causal_of_le hm hs.1 (Icc_subset_Icc_right hs.2))
  have sub := Icc_subset_Icc_left (b := b) hs.1
  have he : ∀ u ∈ Icc s b, Ext d.p (f u) :=
    fun u hu => ⟨(hm (sub hu)).2.1, h u hu⟩
  have hs₂ := d.good.causal_time ((d.path_out (hc.mono sub) he).causal hs.2
    (fun _ hu => d.right_mem (d.out_ext (he _ hu))))
  rw [Function.comp_apply, d.out_time] at hs₂
  exact le_sub_iff_add_le'.mpr (le_trans (add_le_add_left
    (div_le_div_of_nonneg_right hs₁ d.mpos.le) _) hs₂)

lemma stays_right (hc : d.right.lor.CausalOn f (Icc a b))
    (hm : MapsTo f (Icc a b) d.right.dom) (ha : Ext d.p' (f a)) :
    ∀ t ∈ Icc a b, Ext d.p' (f t) := by
  have he' : ∀ t ∈ Icc a b, x (f t) / d.m < d.h → Ext d.p' (f t) := by
    intro t ht h
    exact ⟨(hm ht).2.1, by rwa [d.h', ← div_lt_iff₀' d.mpos]⟩
  intro t ht
  refine he' t ht (d.barrier
    ((continuous_x.comp_continuousOn hc.continuousOn).div_const d.m) (d.div_x_lt ha.2)
    (f b 0 - d.back (f a) 0 / d.m) ?_ t ht)
  intro s hs h
  have hs₁ := d.good.causal_time (hc.causal_of_le hm hs.2 (Icc_subset_Icc_left hs.1))
  have sub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
  have he : ∀ u ∈ Icc a s, Ext d.p' (f u) :=
    fun u hu => he' u (sub hu) (h u hu)
  have hs₂ := hd.good.causal_time ((d.path_back (hc.mono sub) he).causal hs.1
    (fun _ hu => d.left_mem hd (d.back_ext (he _ hu))))
  exact le_sub_comm.mp ((div_le_iff₀' d.mpos).mpr hs₂ |>.trans (sub_le_sub_right hs₁ _))

lemma chron_in {P Q : V 4} (hp : Ext d.p P) (hq : Ext d.p Q)
    (h : d.right.Chron (d.out P) (d.out Q)) : d.left.Chron P Q := by
  obtain ⟨f, hc, hm, ha, hb⟩ := h
  have he := d.stays_right hd (hc.causalOn (fun _ ht => (d.good.sliced (hm ht)).good))
    hm (ha.symm ▸ d.out_ext hp)
  refine ⟨d.back ∘ f, hc.map (fun _ ht => cdAt_flat_iff.mpr (d.cd_back (he _ ht))) ?_,
    (fun _ ht => d.left_mem hd (d.back_ext (he _ ht))),
    (congrArg d.back ha).trans (d.back_out hp), (congrArg d.back hb).trans (d.back_out hq)⟩
  intro t ht v hv
  rw [jac_flat_mulVec]
  exact (d.time_back (he _ ht) v).mpr hv

end

/-!
## Active covectors in outgoing coordinates

By causal transport and terminal velocity, rather than geodesic flow
conjugacy. We record the transformation of the marker.
-/

variable (d : Passage)

lemma left_label (hd : d.Ready) (s : ℝ) (Q : V 4) :
    d.left.label s Q = ang Q :=
  hd.good.air.fly_vertical (fun _ _ => Model.gen_scri d.hp) (mem_univ _) (mem_univ _) _

variable {Q : V 4}

lemma differential_axis (hq : x Q = 0) (e : V 3) :
    fderiv ℝ d.out Q (axis e Q) = axis e (d.out Q) := by
  have h := hq.trans_lt zero_lt_two
  rw [d.differential (ext_scri d.hp hq), dx_axis _ h, axis_time, zero_div, mul_zero,
    add_zero, mul_zero, mul_zero, zero_smul, zero_add, dn_axis _ h,
    axis_polar, d.out_ang_scri hq, hq, d.R_zero, rot_zero]

private lemma left_bil_gen (hq : x Q = 0) (v : V 4) :
    bil (d.left.g Q) v (d.left.gen Q) = fderiv ℝ x Q v := by
  have hb := (ext_scri d.hp hq).band d.hp
  change bil (Model.g d.p Q) v (Scri.gen (Model.g d.p) Q) = _
  rw [Model.gen_scri d.hp hq, ← Model.normal_scri d.hp hq, Scri.normal,
    bil_raise_right (Model.det_g_ne d.hp hb)]
  exact covX_dot ..

private lemma right_bil_gen (hq : x Q = 0) (v : V 4) :
    bil (d.right.g Q) v (d.right.gen Q) = fderiv ℝ x Q v := by
  rw [show d.right.gen Q = tx 1 0 from d.σ.gen d.hp' hq]
  exact d.σ.bil_time hq v

lemma mark_out (hq : x Q = 0) (v : V 4) (e : V 3) :
    mark e (d.out Q) (terminal d.right (d.out Q) (fderiv ℝ d.out Q v)) =
      mark e Q (terminal d.left Q v) / d.m := by
  have he := ext_scri d.hp hq
  rw [mark_terminal, mark_terminal, d.left_bil_gen hq, d.right_bil_gen (d.out_scri hq),
    d.differential_x he, div_div, ← d.differential_axis hq]
  rw [mul_comm, ← neg_mul]
  congr 1
  exact d.isometry he ..

variable [Cyl.API] [Lor.PathCalc] {P p : V 4}

lemma active_out (hd : d.Ready) (hp : Ext d.p P) (h : d.left.Active {P} Q p) :
    ∃ p', d.right.Active {d.out P} (d.out Q) p' ∧
      ∀ e, mark e (d.out Q) p' = mark e Q p / d.m := by
  obtain ⟨r, hr, rfl, rfl⟩ := h
  obtain rfl : r.src = P := hr.src
  have hq := ext_scri d.hp hr.dst
  have hc := hr.toIsRay.causalOn hd.good
  have he := d.stays_left hd hc hr.maps hq
  refine ⟨terminal d.right (d.out r.dst) (fderiv ℝ d.out r.dst (d.left.vel r r.b)), ?_, fun e => ?_⟩
  swap
  · rw [hr.toEnds.endCov_vel hd.good]
    exact d.mark_out hr.dst _ e
  refine d.good.active_of_terminal (mem_singleton _) ?_ (d.out_scri hr.dst) ?_
    hr.lt (d.path_out hc he) (fun _ ht => d.right_mem (d.out_ext (he _ ht)))
    (Lor.Causal.refl (d.right_mem (d.out_ext hp))) rfl ?_ ?_
  · rw [d.out_x hp]; exact mul_pos d.mpos hr.toEnds.src_pos
  · rintro ⟨_, rfl : _ = _, hm⟩
    exact hr.not_chron ⟨_, rfl, d.chron_in hd hp hq hm⟩
  · exact (d.diff_out hq).hasFDerivAt.comp_hasDerivWithinAt _ (hr.toIsRay.deriv_pos hr.right)
  · intro hv
    have e := d.differential_x hq (d.left.vel r r.b)
    rw [hv, map_zero] at e
    exact (mul_neg_of_pos_of_neg d.mpos (hr.toEnds.transverse hd.good)).ne' e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer.Passage
