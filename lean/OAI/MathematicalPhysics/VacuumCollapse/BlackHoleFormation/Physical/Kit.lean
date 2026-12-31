module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalProvisions
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.KitHearth
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.KitHarbor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.VIPhysicalKitGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Threshold

/-!
# Assembly entry point
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
namespace Physical
open SmoothBranching

open Set Filter SmoothBranching.Glue
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-!
## Shortening a core certificate
-/

section

open SmoothBranching.World SmoothBranching.World.Panel Pulse.Old

open SmoothBranching.ADS

lemma labels_eq {s : Trim} (hs : s.Good) :
    labels s.ann = {x | 0 ≤ Attach.lip (fun n => s.r (0, n)) x} := by
  have he : {x | tx 0 x ∈ s.ann} = {x | rad x ∈ Icc rim (s.r (0, angle x))} := by
    refine Set.ext fun x => ?_
    change ((tx 0 x 0 ≤ 0 ∧ _) ∧ s.gap (tx 0 x) ≤ 0) ↔ _
    rw [RadGraph.gap, RadGraph.base, sp_tx, sub_nonpos]
    exact ⟨fun h => ⟨h.1.2.1, h.2⟩, fun h =>
      ⟨⟨le_rfl, h.1, h.2.trans (hs.bound le_rfl (rad_angle x)).2⟩, h.2⟩⟩
  rw [labels, he]
  have hb : rim ≤ radiusAt 1 := by rw [← radiusAt_zero]; exact radiusAt_strictMono.monotone zero_le_one
  exact Set.ext fun x => (Attach.lip_nonneg_iff (f := fun n => s.r (0, n)) (fun n hn =>
    let h := hs.bound le_rfl hn
    ⟨hb.trans h.1.le, h.2.trans (by norm_num [stop])⟩)).symm

public theorem provideFuel [LowerAPI] : Hearth.FuelAPI where
  of_cert {k c} hk hc hl := by
    obtain ⟨s, _, hf, fold, wide⟩ := hc.fills
    rw [hl] at hf
    let t : Trim := ⟨c.h.toRadGraph⟩
    have ht : t.Good :=
      { cont := fun _ hp =>
          (hc.horizon.reg.cd hp.1 hp.2).continuousAt.continuousWithinAt
        bound := fun hx hn =>
          let h := wide _ hx _ hn
          ⟨h.1, h.2.le.trans (hf.trim.bound hx hn).2⟩ }
    have hsub : t.ann ⊆ s.ann := fun p hp =>
      ⟨hp.1, sub_nonpos.mpr <| (sub_nonpos.mp hp.2).trans
        (wide _ hp.1.1 _ (rad_angle (sp p))).2.le⟩
    have hk' : (40 : ℕ∞ω) ≤ k + 1 := by exact_mod_cast (show 40 ≤ k + 1 by omega)
    constructor
    · rw [fold]
      exact (hf.narrow hk' ht hsub).payload (by decide) (by decide)
    · exact (labels_eq ht).trans (Set.ext fun x => show 0 ≤ rad x - c.sec x ↔ _ from sub_nonneg)

end

/-!
## Turning provisions into a setup

The cut and minus-face sets line up exactly with the corresponding
ferry sets; no gluing choices here except the ones supplied by the two
single-spacetime assembly APIs.
-/

open Pulse Kerr

namespace Provisions

variable {a : Hearth} {b : Ferry} {Y : Tab} {r : b.Foot Y}

lemma cut_sub (h : b.Match a) : a.b.cut ⊆ b.bottom := by
  rintro p ⟨hp, hx, hx'⟩
  refine ⟨hp.trans h.seam.symm, hx, ?_⟩
  rw [h.height (ang p) (rad_ang hx)]
  exact hx'

lemma apFace_sub (h : b.Match a) : a.apFace ⊆ b.minus :=
  fun _ hq => ⟨h.seam.le.trans hq.2, hq.1⟩

lemma cut_source (h : b.Match a) (hr : r.Yes) : a.b.cut ⊆ r.pp.source :=
  fun _ hp => hr.srcP (Or.inl (hr.shape.bottom_sub (cut_sub h hp)))

lemma receiver (h : b.Match a)
    (hy : Y.Ok 0 40 univ) (hy' : Y.h.Regular 1 univ) (hr : r.Yes) :
    a.Receiver Y r.K r.pp where
  margin := ⟨univ, hy, hy', subset_univ _, by rw [hr.closedK.closure_eq]; exact inter_subset_left⟩
  source := cut_source h hr
  maps _ hp := Or.inl (hr.subB (mem_image_of_mem _ (cut_sub h hp)))
  chart := hr.chartP
  omega _ hp := by
    filter_upwards [r.pp.open_source.mem_nhds (cut_source h hr hp)] with q hq
    rw [← h.length]
    exact hr.omegaP hq
  after_cut p hp := by
    have hp' := cut_source h hr hp
    have hpb : r.pp p ∈ r.B := mem_image_of_mem _ (cut_sub h hp)
    have near : ∀ᶠ q in 𝓝 p, r.pp q ∉ r.D :=
      (r.pp.continuousAt hp').eventually
        (hr.closedD.isOpen_compl.mem_nhds (disjoint_left.mp hr.BD hpb))
    filter_upwards [near, r.pp.open_source.mem_nhds hp'] with q hn hq hqk
    rw [← h.seam]
    exact ((hr.sP hq).mp (hqk.resolve_right hn)).1
  metric p hp := by
    filter_upwards [r.pp.open_source.mem_nhds (cut_source h hr hp), h.metric p hp] with q hq heq hw
    rw [← heq hw]
    exact congrArg Cone.g (hr.metricP hq)
  inward _ hp := by
    rw [Lor.causal, hr.metricP (cut_source h hr hp)]
    exact hr.shape.bottom_inward (cut_sub h hp)

lemma apFace_source (h : b.Match a) (hr : r.Yes) : a.apFace ⊆ r.pp.source :=
  fun _ hp => hr.srcP (Or.inl (hr.shape.minus_sub (apFace_sub h hp)))

lemma door (h : b.Match a) (hr : r.Yes) :
    a.Door Y r.K r.pp b.hP.mat where
  source := apFace_source h hr
  maps _ hp := Or.inl (hr.subM (mem_image_of_mem _ (apFace_sub h hp)))
  chart := hr.chartP
  omega _ hp := by
    filter_upwards [r.pp.open_source.mem_nhds (apFace_source h hr hp)] with q hq
    rw [← h.length]
    exact hr.omegaP hq
  metric _ hp := by
    filter_upwards [r.pp.open_source.mem_nhds (apFace_source h hr hp)] with q hq
    exact congrArg Cone.g (hr.metricP hq)
  smooth _ hp := hr.shape.minus_smooth (apFace_sub h hp)
  inward _ hp := by
    rw [Lor.causal, hr.metricP (apFace_source h hr hp)]
    exact hr.shape.minus_inward (apFace_sub h hp)

lemma transport {X : Tab} (e : OpenPartialHomeomorph Y.N X.N) :
    e '' r.K = (r.map e).K := by
  unfold Ferry.Foot.K Ferry.Foot.S Ferry.Foot.D
  rw [image_union, image_union]
  simp only [image_image]
  rfl

public theorem provide [Hearth.API] [WelcomeAPI] : Provisions.API where
  input h := by
    obtain ⟨Y, r, hy, hy', hr, move⟩ := h.avail
    obtain ⟨X, e, s, hx, hx', he, hs, meet, joint⟩ :=
      Hearth.works h.hearth (receiver h.matchAP hy hy' hr)
    rw [transport] at meet
    have hf := move X e he hx hx'
    refine ⟨⟨X, s, r.map e⟩,
      ⟨h.hearth, hx, hx', hs, joint, hf, meet, h.matchAP.seam, h.matchAP.height⟩,
      h.cert, h.live, h.steep, h.finale, h.edge, ?_⟩
    exact WelcomeAPI.harbor h.hearth hx hx' hs meet hf.closedK
      (cut_source h.matchAP hf) (door h.matchAP hf) h.reads

end Provisions

end Physical
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Physical.provideFuel
attribute [scoped instance] BlackHoleFormation.Physical.Provisions.provide
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
