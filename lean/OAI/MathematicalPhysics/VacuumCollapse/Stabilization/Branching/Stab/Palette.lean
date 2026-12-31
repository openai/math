module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationWiring
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.KeyAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Palette

open scoped Names

open_stabilization_methods

/-!
# Meters at a palette station

Connecting the chamber metrics, the physical metrics, and the local
meter footprints. See Hc6–8 and Xm. This applies before considering rank,
so only uses the geometric invariants.
-/

set_option autoImplicit false

public section

open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open Cal Set
open scoped SmoothBranching.FastInstances

variable [SiteCore] [SiteData] [Cusp.Engine] [KeyAPI]
  {e : Env} {laser : Bool} {s : Console e.θ} (h : Palette e laser s)
include h

private lemma dual : Stereo e s ∧ Stereo.Zero e s :=
  KeyAPI.stereo h.outline.story h.outline.cues.marks h.keyed h.outline.live.aligned.periodic_g

lemma stereo : Stereo e s := h.dual.1

lemma zero : Stereo.Zero e s := h.dual.2

lemma outputs (i : s.board) : s.outputs i = 0 := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | row r => exact h.zero.row r ((row_mem_board ..).mp hi)
  | pin i => exact h.zero.pin i ((pin_mem_board ..).mp hi)
  | alloc i => exact congrFun (congrFun h.outline.cues.muted i.1) i.2

private lemma palette_depth : MR.depth s.cmd + 2 ≤ e.θ.palette := by
  rw [MR.depth, h.stereo.job, h.outline.story.legit.job_loss]
  upar at h.outline.live.valid.tower

lemma wired : s.Wired keyhole where
  works := h.stereo.works.of_le (by upar at h.outline.live.valid.tower)
  east_works := h.stereo.east_works
  reads := ⟨h.stereo.accepts, h.stereo.live⟩
  west _ hx := h.outline.story.cover.west (interior_subset hx)
  east _ hx := h.outline.story.cover.east hx
  period := by rw [h.stereo.job]; rfl
  depth := h.palette_depth.trans (by
    unfold Turf.pitch Turf.sound Turf.cash
    upar at h.outline.live.valid.tower)

lemma arms [MR.IsoAPI] : MR.Arms keyhole s.toRun s.cmd where
  toReads := h.wired.reads
  works := h.wired.works
  period := by rw [h.wired.period]; exact h.outline.live.periodic.u
  slicedI x hx := (h.outline.story.cover.metricI x (interior_subset hx)).1.sliced_near.self_of_nhds
  slicedE := h.outline.story.cover.slicedE
  east_works := h.wired.east_works
  u := MR.IsoAPI.clean h.palette_depth h.outline.iso
  v := MR.IsoAPI.clean h.palette_depth h.outline.union.iso
  recvA i _ _ :=
    (h.outline.union.studio.setup.smooth.recvA i).cd.contDiffAt.of_le (by
      exact Nat.cast_le.mpr (show 6 ≤ e.θ.palette from by upar at h.outline.live.valid.tower))

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Palette
