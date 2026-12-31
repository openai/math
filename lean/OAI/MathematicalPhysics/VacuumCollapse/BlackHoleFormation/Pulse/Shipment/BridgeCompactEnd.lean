module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment.BridgeReflection
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Embark.EmbarkBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemCongr
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Transport

/-!
# Native AP end and old seam
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-!
## The old geometry near the bottom cut

The compact polar seam from the old spacetime is in advanced gauge.
Near it we have a collar, through the scri and edge ends. It is
important that the AP metric there agrees with the old one exactly,
at nonnegative depth.

Agreement with the old AP field from the tank is uniform over
parameters. In this file we localize it at points of this bottom
cut that are strictly within the tank depth.
-/

section
open Kerr Ferry AP AP.Scri
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {s : Shipment} {p : Param} {z : V 4} {q : Pt}

structure Hem (s : Shipment) (z : V 4) : Prop where
  cut : z 0 = s.t.a
  depth : x z ∈ Ico 0 2
  edge : x z ≤ s.e.edge (ang z)
  inside : x z < s.t.W s.t.a

namespace Good

variable (gs : s.Good)
include gs

lemma cargo : s.e.toCargo.Good 40 :=
  let ⟨_, he, _⟩ := gs.embarks; he.cargo

lemma hem_zero (hz : z 0 = s.t.a) (hx : x z = 0) : Hem s z :=
  ⟨hz, by rw [hx]; exact ⟨le_rfl, by norm_num⟩,
    hx.trans_le (gs.cargo.bound (rad_ang (hx.trans_lt (by norm_num)))).1.le,
    hx.trans_lt (gs.depth ⟨le_rfl, gs.aZ.le⟩)⟩

lemma level_near (hz : z 0 = s.t.a) :
    ∀ᶠ y in 𝓝 z, s.t.L =ᶠ[𝓝 (y 0)] level :=
  (continuous_apply 0).continuousAt.eventually
    (hz.symm ▸ gs.runs.flat_start.eventuallyEq_nhds)

lemma old_one (hz : z 0 = s.t.a) :
    s.old =ᶠ[𝓝 z] cg 1 s.e.u :=
  (gs.level_near hz).mono fun _ h => cg_one h.eq_of_nhds

variable [PhysicalAPI]

lemma ribbon (hz : Hem s z) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y in 𝓝 z, ∀ q : Pt,
      event q = y → q.w ∈ Ico 0 2 → q.u ≠ 0 → q ∈ s.e.ribbon s.t.a r := by
  have hx := hz.depth.2
  have c := (gs.cargo.edge (rad_ang hx)).continuousAt
  have he := c.tendsto.comp (contDiffAt_ang (k := 0) hx).continuousAt
  have hw : ∀ᶠ y in 𝓝 z, x y < s.e.edge (ang y) + r :=
    continuous_x.continuousAt.eventually_lt (ContinuousAt.add he continuousAt_const)
      (hz.edge.trans_lt (lt_add_of_pos_right _ hr))
  have hb : Embark.band s.t.a r ∈ 𝓝 (z 0) := hz.cut.symm ▸ Embark.band_mem_nhds hr
  filter_upwards [hw, (continuous_apply 0).continuousAt hb] with y hy hb
  rintro q rfl hw hu
  rw [ang_event hu hw.2, x_event hu hw.2] at hy
  exact ⟨hb, ⟨hw.1, hy.le⟩, hu⟩

lemma old_tinted (hz : Hem s z) :
    ∀ᶠ y in 𝓝 z, ∀ q : Pt, event q = y → q.w ∈ Ico 0 2 → q.u ≠ 0 →
      Tinted (lapse s.t.L) s.e.u q := by
  obtain ⟨_, e, -⟩ := gs.embarks
  filter_upwards [gs.level_near hz.cut, gs.ribbon hz e.width] with y hy hr
  rintro q rfl hw hu
  have he := hr q rfl hw hu
  have hl : lapse s.t.L =ᶠ[𝓝 q] 1 := lapse_eq_one hy
  have he' : lapse level =ᶠ[𝓝 q] lapse s.t.L := by
    rw [show lapse level = 1 from funext lapse_level]
    exact hl.symm
  exact ⟨hu, hw.2, (e.full he).congr (.refl ..) he',
    contDiffAt_const.congr_of_eventuallyEq hl, e.cd he⟩

lemma old_near (hz : Hem s z) :
    ∀ᶠ y in 𝓝 z, 0 ≤ x y → Color s.old y ∧ ContDiffAt ℝ 40 s.old y := by
  obtain ⟨_, e, -⟩ := gs.embarks
  have i := isInv_lapse s.t.L
  filter_upwards [(gs.old_tinted hz).eventually_nhds,
    continuous_x.continuousAt.eventually (eventually_lt_nhds hz.depth.2)]
    with y t hx
  intro h
  refine ⟨open_color i e.equiv t ⟨h, hx⟩, ?_⟩
  have tc := t.self_of_nhds _ (event_liftPt hx) ⟨h, hx⟩ (liftPt_ne hx)
  rw [← event_liftPt hx]
  exact cd_cg tc.valid hx (tc.lapse.of_le (by decide)) tc.field (by decide)
    ((valid_near tc.valid).mono fun _ h => ⟨i _ h, e.equiv _ h⟩)

variable [Tank.PerturbAPI]

lemma seam (hp : p ∈ params) (hz : Hem s z) :
    ∀ᶠ q in 𝓝 (p, z), 0 ≤ x q.2 → s.skin q.1 q.2 = s.old q.2 := by
  obtain ⟨_, e, d⟩ := gs.embarks
  obtain ⟨δ, pos, h⟩ := Tank.PerturbAPI.seam (e.lower (by decide)) (gs.runs.lower (by decide)) d
  have hw : ∀ᶠ y in 𝓝 z, x y < 2 ∧ x y ≤ s.t.W s.t.a + δ :=
    continuous_x.continuousAt.eventually ((eventually_lt_nhds hz.depth.2).and
      (eventually_le_nhds (hz.inside.trans (lt_add_of_pos_right _ pos))))
  filter_upwards [continuousAt_fst.eventually (h.filter_mono (nhds_le_nhdsSet hp)),
    continuousAt_snd.eventually (gs.ribbon hz pos),
    continuousAt_snd.eventually hw] with q h r hw
  intro hx
  by_cases hv : s.t.a ≤ q.2 0
  · have hr := r _ (event_liftPt hw.1) ⟨hx, hw.1⟩ (liftPt_ne hw.1)
    rw [skin_eq hv]
    exact congrArg (fun u => gmat _ u _) (h _ hr hv hw.2)
  · exact ite_eq_right hv

lemma seam_at (hp : p ∈ params) (hz : Hem s z) :
    ∀ᶠ y in 𝓝 z, 0 ≤ x y → s.skin p y = s.old y :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (gs.seam hp hz)

end Good

end

/-!
## Skin: AP representation of compact part

At the hem (starting cut) and in the interior we have both
joint regularity at positive depth (via representatives) and
AP traces at scri.
-/

open Kerr Ferry AP AP.Scri
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

namespace Good

variable [PhysicalAPI] {s : Shipment} (gs : s.Good) {p : Param} (hp : p ∈ params)
    {z : V 4} {q : Pt}
include gs hp

lemma livery (ha : z ∈ s.atrium) (hx : 0 ≤ x z) :
    Livery s.skin p z := by
  have r := gs.ready hp
  have hx₂ := atrium_lt r ha
  refine ⟨s.inside, ?_, ?_⟩
  · have h := atrium_mem r ha hx
    have t := tinted r h
    rw [← event_liftPt hx₂]
    exact joint_cg_cd (u := fun p => (s.c p).u) (l := lapse s.t.L) t.valid hx₂ (isInv_lapse _)
      ((gs.near hp).mono fun _ h => h.slab.equiv)
      t.lapse (r.u_joint h)
  · filter_upwards [continuousAt_fst.eventually (gs.near hp),
      continuousAt_snd.eventually (gs.atrium_open.mem_nhds ha)] with q r ha
    exact fun hx => ⟨skin_eq ha.1.1.le, gs.inside_color r ha hx⟩

lemma livery_cut [Tank.PerturbAPI] (hz : Hem s z) :
    Livery s.skin p z := by
  refine ⟨fun _ => s.old,
    ((gs.old_near hz).self_of_nhds hz.depth.1).2.comp (p, z) contDiffAt_snd, ?_⟩
  filter_upwards [gs.seam hp hz, continuousAt_snd.eventually (gs.old_near hz)] with q e c
  exact fun hx => ⟨e hx, (c hx).1⟩

lemma shiny (hu : q.u ≠ 0) (hw : q.w = 0) (hv : q.v ∈ Ioo s.t.a s.Z) :
    Shiny s.t.L (s.c p).S (oriented (s.skin p)) q := by
  have hv' := Ioo_subset_Icc_self hv
  have hb := gs.depth hv'
  have hx := hw.trans_lt (by norm_num : (0:ℝ)<2)
  have he := x_event hu hx
  have ha : event q ∈ s.atrium := ⟨hv, he.trans_lt (hw.trans_lt hb)⟩
  obtain ⟨U, eU, h⟩ := gs.coat p hp
  have r := gs.ready hp
  refine ⟨(s.c p).u, U, r.slab.equiv, eU, ?_⟩
  have hm := h q ⟨⟨hv', ⟨hw.ge, (hw.trans_lt hb).le⟩, hu⟩, hw⟩
  filter_upwards [hm, (cont_event hu).eventually (gs.atrium_open.mem_nhds ha),
    parameters_near hu hx] with q hm ha hu
  intro hw
  have hv' : s.t.a ≤ q.v := ha.1.1.le
  exact {
    toTinted := atrium_tinted r ha ⟨hw, hu.2⟩ hu.1
    trace := fun hx => by
      have t := r.slab.trace (v := q.v) (Ioo_subset_Icc_self ha.1) hu.1
      rw [← hx] at t
      exact t
    metric := fun _ => oriented_cone_congr (skin_eq ha.1.1.le)
    agrees := (hm.2 hv' hw).symm
    smooth := hm.1 }

variable [Tank.PerturbAPI]

lemma shiny_cut (hu : q.u ≠ 0) (hw : q.w = 0) (hv : q.v = s.t.a) :
    Shiny s.t.L (s.c p).S (oriented (s.skin p)) q := by
  have hx := hw.trans_lt (by norm_num : (0:ℝ)<2)
  have he := x_event hu hx
  have hem := gs.hem_zero (z := event q) hv (he.trans hw)
  obtain ⟨r, e, d⟩ := gs.embarks
  have hd' := (d.filter_mono (nhds_le_nhdsSet hp)).self_of_nhds
  refine ⟨s.e.u, s.e.u, e.equiv, e.equiv, ?_⟩
  have hb : Embark.band s.t.a r ∈ 𝓝 q.v := hv.symm ▸ Embark.band_mem_nhds e.width
  have hS : (s.c p).S =ᶠ[𝓝 (q.v, q.u)] s.e.S := by
    filter_upwards [continuousAt_fst hb, continuousAt_snd.eventually_ne hu] with y hy hu
    exact hd' y.1 hy y.2 hu
  have hc := e.smooth hu
  rw [← hv, ← hw] at hc
  have ct := cont_event hu
  filter_upwards [parameters_near hu hx, ct.eventually (gs.old_tinted hem),
    ct.eventually (gs.seam_at hp hem), ct.eventually (gs.level_near hem.cut),
    hc, cont_v hb, (cont_v.prodMk cont_u).eventually hS.eventuallyEq_nhds]
    with q hu t m hl c hv S
  intro hw
  refine ⟨t q rfl ⟨hw, hu.2⟩ hu.1, fun hx => ?_, fun _ =>
    oriented_cone_congr (m (x_event hu.1 hu.2 ▸ hw)), rfl, c⟩
  have eq := e.bottom hv hu.1
  rw [← hx] at eq
  unfold Encodes
  rw [Trace.emit_congr 1 hl S]
  exact ⟨_, eq⟩

end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment
