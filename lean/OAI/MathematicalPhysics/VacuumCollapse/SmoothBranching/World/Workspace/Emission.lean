module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Pre.Pre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.BoxPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic

/-!
# Emission at the missing tip

Adapter between abstract emission and assembled workspaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace

set_option autoImplicit false

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

variable {w : Workspace} {γ : ℝ → w.N} {l : Filter ℝ} (h : w.Frame)
include h

theorem Frame.escape_tip (ht : w.Tip γ l) (K : Set w.N) (hc : IsCompact K) :
    ∀ᶠ t in l, γ t ∉ K := by
  obtain ⟨T, hT⟩ := (hc.inter_right h.ibox.closed).bddAbove_image
    ((continuousOn_pi.mp h.ibox.continuousOn 0).mono inter_subset_right)
  filter_upwards [ht.1, ht.2.eventually (eventually_gt_atTop T)] with t hi hgt
  intro hk
  exact hgt.not_ge (hT (mem_image_of_mem _ ⟨hk, hi⟩))

omit h in
theorem Pre.late_tip {B : Set w.N} (h' : w.Good) (hb : w.Pre B)
    [Lor.PathTheory] [Lor.LimitAPI]
    (hc : w.h.Cauchy (B ∩ w.P) (range w.σ)) (ht : w.Tip γ l) :
    ∀ᶠ t in l, γ t ∈ w.g.chronFuture (B ∩ w.P) (range w.σ) := by
  rw [h'.same.chronFuture]
  filter_upwards [ht.1, ht.2.eventually (eventually_gt_atTop 0)] with t hi hgt
  have hm : γ t ∈ w.I ∪ w.leg := Or.inl hi
  rw [h'.i_union] at hm
  have hs : 0 < w.start (γ t) := lt_of_le_of_ne hm.2.1
    (Ne.symm ((h'.start_i hi).not.mpr hgt.ne'))
  obtain ⟨p, hp, e, ht⟩ := (h'.good.mono (subset_univ _)).exists_timelike_line
    (hb.open_M h') (hb.i_M h' hi)
  obtain ⟨a, ha⟩ := hc.meets hp
  rw [← e] at hs ⊢
  have ha0 : a < 0 := by
    by_contra! hge
    rw [h'.range_σ] at ha
    have hz := ha.2
    have hc := (hp.causal hge).mono (inter_subset_right.trans (h'.PD.trans h'.DW))
    rw [h'.start_cut.eq hc hs.le hz.le, hz] at hs
    exact lt_irrefl _ hs
  exact ⟨_, ha, (ht.mono (subset_univ _)).chron ha0 (fun x _ => hp.mem x)⟩

variable {p : Emitter.Profile}

theorem Frame.tip_iff (hd : p.D = disk) :
    w.Tip γ l ↔ Emitter.Tip p w.ic γ l := by
  unfold Emitter.Tip
  rw [hd]
  constructor
  · rintro ⟨he, ht⟩
    exact ⟨he.mono (fun _ hx => ⟨h.ibox.source hx, (h.ibox.mapsTo hx).2⟩), ht⟩
  · rintro ⟨he, ht⟩
    refine ⟨?_, ht⟩
    filter_upwards [he, ht.eventually (eventually_ge_atTop 0)] with t hx hge
    rw [← w.ic.left_inv hx.1]
    exact h.ibox.mapsTo_symm ⟨hge, hx.2⟩

theorem Frame.realizes (U : Set w.N) (ho : IsOpen U) (i_subset : w.I ⊆ U) (sub : U ⊆ w.P)
    {gi : V 4 → Mat 4 4} (hd : p.D = disk) (k : BoxMatchGerm w.g w.ic iCoords gi) :
    Emitter.Realizes p w.ic w.g U gi where
  regular := h.regular.mono ho sub
  chart := h.ibox.chart.of_le (by decide)
  cylinder := by
    rw [hd]
    filter_upwards [eventually_ge_atTop 0] with t ht
    intro x hx
    have hm : tx t x ∈ iCoords := ⟨by simpa, by simpa⟩
    exact ⟨h.ibox.target hm, i_subset (h.ibox.mapsTo_symm hm), k _ hm⟩
  sliced := by
    rw [hd]
    filter_upwards [eventually_ge_atTop 0] with t ht
    intro x hx
    have hm : tx t x ∈ iCoords := ⟨by simpa, by simpa⟩
    have hi := h.ibox.mapsTo_symm hm
    have ht := h.temporal_τ _ hi
    exact k.boxMatch.sliced h.ibox hm (h.regular.good _ (h.i_subset hi))
      ⟨ht.cdAt, by rw [h.same.causal]; exact ht.pos⟩

omit h in
theorem Good.realizes (h' : w.Good) {B : Set w.N} (hb : w.Pre B)
    {gi : V 4 → Mat 4 4} (hd : p.D = disk) (k : BoxMatchGerm w.g w.ic iCoords gi) :
    Emitter.Realizes p w.ic w.g (B ∩ w.P) gi :=
  h'.toFrame.realizes _ (hb.open_M h') (hb.i_M h') inter_subset_right hd k

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace
