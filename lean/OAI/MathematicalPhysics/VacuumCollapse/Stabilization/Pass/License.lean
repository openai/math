module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.Mount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGBasic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass

open Stabilization

/-!
# The reverse license

There are enough devices even if we require their strictly protected
parts (away from the source itself) to stay in the open gap on the inside.
This is where absence of write gates is convenient.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Hb SmoothBranching.Bichar
open scoped Topology ContDiff Matrix.Norms.Elementwise
open Stabilization.Branching.Cal SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.Cyl Stabilization.Branching.Cyl SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix
open SmoothBranching.Geometry

variable [SiteCore] [HeaderFace]

lemma enclosure_mem {φ : Farm} {r} {s : Shell} (h : Header φ r s)
    {x} (hg : s.sheet.gap x ≤ 0) : x ∈ interior enclosure := by
  have hr : rad (sp x) ≤ s.sheet.r (x 0) (angle (sp x)) := sub_nonpos.mp hg
  have hl : rad (sp x) < 0.125 :=
    lt_trans (hr.trans_lt (h.front.band _ _).2) (by norm_num)
  exact mem_interior_iff_mem_nhds.mpr
    ((continuous_rad.comp continuous_sp).continuousAt (ge_mem_nhds hl))

lemma vault_mem {φ : Farm} {r} {s : Shell} (h : Header φ r s)
    {x} (hg : s.sheet.gap x < 0) : x ∈ interior (vault s) :=
  mem_interior_iff_mem_nhds.mpr (inter_mem
    (mem_interior_iff_mem_nhds.mp (enclosure_mem h hg.le))
    (h.setting.valid.radGraph_reg.eventually_neg trivial hg))

lemma red_gap {φ : Farm} {r} {s : Shell} (h : Header φ r s) (t) :
    s.sheet.gap (Frame.point s.i (s.red 0) t) = 0 := by
  change s.sheet.gap (tx t (pRay s.i 0 (s.red 0) t).1) = _
  rw [h.pRay_red]
  exact h.setting.valid.gap_pt ..

lemma aperture_open [DAGAPI] {f : Env} {s : Site} {r}
    (h : Header f.farm r s.shell) (hm : SiteMarks f s) (nw : f.circuit.writes = ∅) :
    (aperture s.shell).Open (f.job s.P) s.i s.program := by
  have hb n (hn : n ∈ f.circuit.nodes) (t : ℝ) :
      s.shell.sheet.gap (s.program.bridgePoint s.i n t) < 0 :=
    hm.geo.dag.inside n hn t
  have hx x (hx : x ∈ f.circuit.sockets) t (ht : t ∈ s.program.half x) :
      s.shell.sheet.gap (s.program.point s.i x.cord t) < 0 := by
    have hl : signed x.side (s.program.time x.cord) ≤ signed x.side t := by
      change 0 ≤ signed x.side _ at ht
      revert ht
      cases x.side <;> simp [signed, sub_nonneg]
    refine lt_of_le_of_ne ((hm.geo.socket hx).gap hl) (fun he => ?_)
    obtain ⟨-,i,rfl,hw⟩ := (hm.geo.socket hx).write_only hl he
    have a := f.circuit.arm_mem_sockets.mp hx
    have b : i.gate ∈ f.circuit.writes :=
      f.circuit.mem_writes.mpr ⟨(f.circuit.mem_arms.mp a).1,hw⟩
    simp [nw] at b
  refine ⟨?_, fun n hn t _ => vault_mem h (hb n hn t), fun _ _ => univ_mem,
    fun x ha t ht => vault_mem h (hx x ha t ht), one_pos⟩
  simp only [protectedRays, union_subset_iff, range_subset_iff, iUnion_subset_iff]
  refine ⟨⟨fun t => ?_, fun n hn t => enclosure_mem h (hb n hn t).le⟩, ?_⟩
  · rw [hm.geo.source]
    exact enclosure_mem h (red_gap h t).le
  · rintro x ha _ ⟨t,ht,rfl⟩
    exact enclosure_mem h (hx x ha t ht).le

variable [SiteData] [HeaderWorld] [SiteContinuation]
variable [MarkAPI] [TransitionAPI] [DAGAPI]

private lemma license {f e} (h : Partner f e) : PolicyLicense e where
  repeatable {s} hg ha _ hm := by
    obtain ⟨hp,hs⟩ := h.supports_iff.mp ha
    have hc := face_cd hg.cd
    have hl : (f.job s.P).loss ≤ e.eastDepth := by rw [← h.loss s.P]; omega
    exact h.supports_iff.mpr ⟨hp.rep hm, hs.rep hp.header
      ⟨hc.at_zero, fun hx => (hc.contDiffAt hx).of_le (Nat.cast_le.mpr hl)⟩ hm⟩
  install {s} hg ha := by
    obtain ⟨hp,hs⟩ := h.supports_iff.mp ha
    have ho := aperture_open hp.header hs h.noWrite
    have hr : MarkReg (f.job s.P).loss f.circuit s.rev.i s.record :=
      fun _ hy => ((h.scene hg).reg _ (by omega) _ (interior_subset (ho.rays hy))).2
    obtain ⟨k,z,hb⟩ := MarkAPI.build hs.marked hr ho f.θ.S
    obtain ⟨c,u,rfl,eq,hi⟩ := card_of_mount hb.mounted
    let j := f.job s.P
    rw [h.partner]
    refine ⟨c.device j, u, fun u' hu => ?_⟩
    have hi' := hi.congr hu
    refine ⟨⟨c,hb.works,rfl,hi'⟩,⟨c,rfl,hi',?_⟩⟩
    rw [← c.knob_congr _ hu, show c.knob j u = z from eq]
    exact hb
  valid hg ha _ _ ht := by
    have ht' := ht
    rw [h.partner] at ht'
    obtain ⟨c,hw,rfl,hi⟩ := ht'
    have hc := h.scene hg
    exact ⟨ha, ht, (keys_disjoint _ _).symm, Card.works (hw.of_le (h.six hg)) hc.depth,
      hc.live hi.mounted.accepts, hc.zero hi, hc.update hi⟩
  transition {s} hg {m} hm _ _ ht _ _ ht' hs := by
    have hs₁ := ht.mount
    have hs₂ := ht'.mount
    rw [h.partner] at hs₁ hs₂
    obtain ⟨c,hw,rfl,hi⟩ := hs₁
    obtain ⟨c',hw',rfl,hi'⟩ := hs₂
    have he : f.job (s.rep m).P = (f.job s.P).repeatP m := by
      rw [Site.P, Site.rep_shell, Shell.rep_P]
      rfl
    rw [he] at hi' hw' ⊢
    exact (h.scene hg).transition hm (hw.of_le (h.six hg))
      (hw'.of_le (h.six hg)) hi hi' hs
  drift hg _ _ ht _ _ hm hc htends hk hr hz := by
    have hh := ht.mount
    rw [h.partner] at hh
    obtain ⟨c,hw,rfl,hi⟩ := hh
    exact Motion.drift ⟨hg,hm,hc,htends⟩ h ht.supports hw hi hk hr hz

theorem licenseAPI : PassAPI where
  license := license
  gauge h hg ht := by
    have hs := ht.mount
    rw [h.partner] at hs
    obtain ⟨c,hw,rfl,hi⟩ := hs
    intro _ _ hv
    exact (h.scene hg).gauge rfl (hw.of_le (h.six hg)) hi
      (h.arithmetic hg.header.choose_spec.farm).2.2 hv
  diff_eq h hg _ _ hw hi _ hv hc du b := by
    have := (h.scene hg).dval_iff (hw.of_le (h.six hg)) hi (east_form hv hc) du b
    rw [mirror] at this
    exact this
  unpack {_ _ s} h hg _ _ hw hm := by
    have := (h.scene hg).solve hw hm.live hm.zero s.record
    rwa [hm.update] at this

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Pass.licenseAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass
