module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Shell
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.ExteriorEstimatesForOneMatchedSlot
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.GeometricInputsToInteriorEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Origins
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Addendum
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Tale
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Report
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Story
public import OAI.Analysis.AsymptoticField.Flow.Param
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Trajectory.Basic
import OAI.Analysis.AsymptoticField.Flow.RoomAPI

/-!
# Work and film guides (§A18)

Two parts of the trajectory guard lend themselves to guiding
trajectories in the actual layer flow:

* After deep winding, while packing, within the inset workspace.
  (Available for every point there.)
* Later, to catch any hit on the film, from either direction.
  Here the film need not be physically active; there are stable
  trajectories across the era through every point of the film.

We extract guides from stage-local trajectory estimates, and
compare the velocity along them with the reference velocity.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Stress OAI.Analysis.AsymptoticField.Trajectory
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer.Guard

open Analysis.AsymptoticField Set JoinedLayer
open scoped FastCol

/-! ## Covering a moving set by stable threads -/

section
variable [Scale]

/-- Stable threads for an entire era. -/
private structure Thread (u : Wind) (F : 𝓡 → Set AsymptoticVector3)
    (a b : 𝓡) (C : ℝ) (x : 𝓡 → AsymptoticVector3) : Prop where
  traj : CTraj u x (uIcc a b)
  mem : ∀ s ∈ uIcc a b, x s ∈ F s
  stable : LinStable (clin u x) a b C
  reverse : LinStable (clin u x) b a C

/-- A thread through any point at any time. -/
private def Cover (u : Wind) (F : 𝓡 → Set AsymptoticVector3) (a b : 𝓡) (C : ℝ) : Prop :=
  ∀ ⦃s⦄, s ∈ uIcc a b → ∀ ⦃z⦄, z ∈ F s →
    ∃ x, Thread u F a b C x ∧ x s = z

variable {u : Wind} {F : 𝓡 → Set AsymptoticVector3} {a b c : 𝓡} {C : ℝ}

/-- For ambient workspace: splice trajectories at the desired point,
then room controls any such trajectory. -/
private theorem cover_room {v : Wind} {W L : ℝ}
    (h : Room u v (uIcc a b) W L C) (l : L ≤ W) :
    Cover u (fun _ => {x | ‖x‖ ≤ W}) a b C := by
  intro s hs z hz
  obtain ⟨x, hx, xs⟩ := h.exists_traj (uIcc_subset_uIcc hs left_mem_uIcc) hz
  obtain ⟨y, hy, ys⟩ := h.exists_traj (uIcc_subset_uIcc hs right_mem_uIcc) hz
  rw [uIcc_comm] at hx
  obtain ⟨w, hw, lft, -⟩ := hx.splice hy hs (xs.trans ys.symm)
  have ws := (lft right_mem_uIcc).trans xs
  have ball (t) (ht : t ∈ uIcc a b) : ‖w t‖ ≤ W :=
    h.stays l (uIcc_subset_uIcc hs ht) (hw.mono (uIcc_subset_uIcc hs ht)) (ws.symm ▸ hz)
  refine ⟨w, ⟨hw, ball, h.stable (Subset.refl _) hw (ball a left_mem_uIcc), ?_⟩, ws⟩
  exact h.stable (uIcc_comm b a).subset (by rwa [uIcc_comm]) (ball b right_mem_uIcc)

/-- For film: we only need existence with good linear stability,
as regularity then gives uniqueness. Trace backward from the desired
point, then trace forward across the whole era. By uniqueness this
trajectory hits that point; tracing it in reverse controls stability
in the other direction as well. -/
private theorem cover_carries
    (hu : RegularOn (Function.uncurry u) (uIcc a b ×ˢ univ))
    (hc : PhysicalLayer.Carries (uIcc a b) u F C) : Cover u F a b C := by
  intro s hs z hz
  obtain ⟨y, hy, hys, m, -⟩ := hc (uIcc_subset_uIcc hs left_mem_uIcc) hz
  obtain ⟨x, hx, hxa, n, hst⟩ := hc (Subset.refl _) (m a right_mem_uIcc)
  refine ⟨x, ⟨hx, n, hst, ?_⟩, ?_⟩
  · obtain ⟨w, hw, hwb, -, hrev⟩ := hc
      (uIcc_subset_uIcc right_mem_uIcc left_mem_uIcc) (n b right_mem_uIcc)
    have g : GoodFlow u b a (x b) :=
      StableFlow.good ⟨w, hw, hwb, C, hrev⟩ (by rwa [uIcc_comm])
    exact hrev.clin_congr ((g.eq (by rwa [uIcc_comm]) rfl).trans (g.eq hw hwb).symm)
  · have g : GoodFlow u a b (y a) := StableFlow.good ⟨x, hx, hxa, C, hst⟩ hu
    rw [uIcc_comm] at hy
    exact (g.eq hx hxa hs).trans ((g.unique _ hs _ hy rfl).symm.trans hys)

private theorem thread_append {x y} (hx : Thread u F a b C x) (hy : Thread u F b c C y)
    (hb : b ∈ uIcc a c) (e : x b = y b) :
    ∃ z, Thread u F a c (C * C) z ∧ EqOn z x (uIcc a b) ∧ EqOn z y (uIcc b c) := by
  obtain ⟨z, hz, l, r⟩ := hx.traj.splice hy.traj hb e
  refine ⟨z, ⟨hz, ?_, ?_, ?_⟩, l, r⟩
  · intro s hs
    rcases uIcc_subset_uIcc_union_uIcc (b := b) hs with h | h
    · rw [l h]; exact hx.mem s h
    · rw [r h]; exact hy.mem s h
  · exact (hx.stable.clin_congr l).trans (hy.stable.clin_congr r) hb
  · rw [uIcc_comm] at hb l r
    exact (hy.reverse.clin_congr r).trans (hx.reverse.clin_congr l) hb

/-- Compose covers (for the two archival periods). -/
private theorem cover_append (h : Cover u F a b C) (k : Cover u F b c C)
    (hb : b ∈ uIcc a c) : Cover u F a c (C * C) := by
  intro s hs z hz
  rcases uIcc_subset_uIcc_union_uIcc (b := b) hs with hs | hs
  · obtain ⟨x, hx, hxs⟩ := h hs hz
    obtain ⟨y, hy, hyb⟩ := k left_mem_uIcc (hx.mem b right_mem_uIcc)
    obtain ⟨_, g, l, -⟩ := thread_append hx hy hb hyb.symm
    exact ⟨_, g, (l hs).trans hxs⟩
  · obtain ⟨y, hy, hys⟩ := k hs hz
    obtain ⟨x, hx, hxb⟩ := h right_mem_uIcc (hy.mem b left_mem_uIcc)
    obtain ⟨_, g, -, r⟩ := thread_append hx hy hb hxb
    exact ⟨_, g, (r hs).trans hys⟩

end

section
open Transfer
wvariable FarApart Recorded Shell

private theorem gap_page {s x} (hs : s ∈ Icc BufferedCylinder.Day.park Slot.last)
    (small : ‖x‖ ≤ postRad) (out : Unoccluded s x) :
    VGap (Page.layer.current Page.v) Keel.v (micro 282) s x := by
  have eq : Page.layer.current Page.v = baseBody + Event.ambient := by
    funext s x
    rw [Vortex.current, Pi.add_apply, Pi.add_apply, baseBody, Recorded.body,
      Recorded.ambient, Raw.vel, one_smul, add_comm]
  rw [eq]
  exact (Shell.riding hs small out).symm.weaken (by tfast)

end

/-! ## Across packing -/

section
open HyperfiniteJoining BufferedCylinder.Day

theorem parkingStep :
    WStep (FarApart BufferedCylinder.Dates BufferedCylinder.DayOK Tick) (: Parking) := by
  filter_upwards with p
  intros
  exact ⟨BufferedCylinder.back_lt_park.le,
    BufferedCylinder.Dates.park_lt.le.trans (Tick.tip.trans Tick.fold).le⟩

private theorem one_budget [p : Params] : 1 ≤ budget :=
  Real.one_le_exp (p.B_pos _).le

/-- Follow the packing stages at base stress in the inset workspace.
Also record the exit cone — this is where we use the good control
even at the folding stage. -/
class PackRoom [Scale] [Params] [Page] [BufferedCylinder.Day]
    [MovingLoop.Score] [MovingLoop.Session] : Prop where
  room : Room (Page.layer.current Page.v) Page.v (Icc park ChargingGeometry.entry)
    workRad ‖TwoRegionControl.rSide‖ (large 270)
  cone : ∀ y, CTraj (Page.layer.current Page.v) y (Icc park ChargingGeometry.entry) →
    ‖y park‖ ≤ ‖dRad‖ → Cone (y ChargingGeometry.entry) 102

section
wvariable Parking Tock SeasonSet FromRT FromTip BufferedCylinder.Pieces Tip.TaleLaw

/-- On the first two pieces (RT tail, tips) the room is even tighter. -/
private theorem stow :
    Room (Page.layer.current Page.v) Page.v (Icc park Slot.flip)
      workspace 1 (budget * budget) := by
  have after : BufferedCylinder.Signal.launch ≤ park :=
    Tock.launch ▸ Tock.future.le.trans Parking.time.1
  have rt : Icc park BufferedCylinder.tEnd ⊆ rtStage :=
    (Icc_subset_Icc_left after).trans Icc_subset_stage
  have w : Room (Page.layer.current Page.v) Page.v
    (Icc park BufferedCylinder.tEnd)
      workspace 1 budget := by
    have h := (BufferedCylinder.Pieces.late SeasonSet.valid).room
    exact (h.mono Icc_subset_stage).congr (FromRT.shows.flow.mono rt)
      (FromRT.shows.ambient.mono rt)
  have z : Room (Page.layer.current Page.v) Page.v tipStage workspace 1 budget :=
    (Tip.TaleLaw.ambient SeasonSet.valid).room.congr FromTip.shows.flow
      FromTip.shows.ambient
  have hw : 1 ≤ workspace := Real.one_le_exp (Params.S_pos _ _).le
  exact w.cut z (b := BufferedCylinder.tEnd) hw one_budget one_budget
    (fun _ h => ⟨h.1.1, h.2⟩) (fun _ h => Icc_subset_stage ⟨h.2, h.1.2⟩)

end

private theorem side_work [Scale] [Params] [FarApart] : ‖TwoRegionControl.rSide‖ ≤ workRad := by tfast

theorem pack_step :
    WStep (Parking BufferedCylinder.Dates Tick Tock SeasonSet
      FromRT FromTip BufferedCylinder.Pieces Tip.TaleLaw
      FarApart PromptSet FromFold FoldingLayer.TaleLaw FoldingLayer.Split) (: PackRoom) := by
  filter_upwards with p
  intros
  have seam : park ≤ Slot.flip := BufferedCylinder.Dates.park_lt.le.trans Tick.tip.le
  have narrow : workRad ≤ workspace := by tfast
  have l := stow.shrink narrow
  have sub : Icc Slot.flip ChargingGeometry.entry ⊆ foldStage := Icc_subset_stage
  have like := FromFold.shows.flow
  constructor
  · have v := (FoldingLayer.TaleLaw.ambient PromptSet.ok).room
    have r := ((v.congr like FromFold.shows.ambient).mono sub).shrink narrow
    have B := one_le_mul_of_one_le_of_one_le one_budget one_budget
    refine ((l.loosen (by tfast)).cut r (b := Slot.flip) side_work B one_budget
      (fun _ s => ⟨s.1.1, s.2⟩) (fun _ s => ⟨s.2, s.1.2⟩)).weaken ?_
    tfast
  intro y hy hd
  -- Preserve radius, above unit, *through* the tips.
  have small : ‖y Slot.flip‖ ≤ ‖dRad‖ := by
    have k := (uIcc_of_le seam).subset
    exact (l.shrink (by tfast)).stays (by tfast) k
      (hy.mono (k.trans (Icc_subset_Icc_right Tick.fold.le))) hd
  have hy := hy.mono (Icc_subset_Icc_left seam)
  have lim : ‖y Slot.flip‖ ≤ scalePowerNorm (p.S 232) :=
    small.trans (by rw [dRad, ns, norm_cpowN])
  obtain ⟨d, g⟩ := FoldingLayer.Split.cone PromptSet.ok y
    (hy.congr_field (fun _ ht => congrFun (like (sub ht)).symm _)) lim
  exact ⟨d.trans (by tfast), by simpa using g⟩

open Transfer

theorem workStep :
    WStep (FarApart TargetCone PackRoom Recorded Shell) (: Work) := by
  filter_upwards with p
  intros
  constructor
  intro t y ht hy
  have h := PackRoom.room
  rw [← uIcc_of_le (ht.1.trans ht.2)] at h
  obtain ⟨x, g, e⟩ := cover_room h side_work (Icc_subset_uIcc ht) hy
  have tr := g.traj.mono Icc_subset_uIcc
  have bound (s) (hs : s ∈ Icc park ChargingGeometry.entry) :
    ‖x s‖ ≤ workRad := g.mem s (Icc_subset_uIcc hs)
  refine ⟨_, x, ⟨tr, g.stable, g.reverse, ?_⟩, e, ?_⟩
  · intro s hs
    have hi : s ≤ 1 := hs.2.trans
      (ChargingGeometry.entry_lt_join.trans
        (ChargingGeometry.join_lt_calm.trans ChargingGeometry.calm_lt_one)).le
    exact gap_page ⟨hs.1, hi.trans Slot.one_lt_last.le⟩ ((bound s hs).trans (by tfast)) (Or.inl hi)
  rintro rfl hd
  refine ⟨fun s hs => (bound s hs).trans (by tfast), ?_⟩
  have land := PackRoom.cone x tr (e.symm ▸ hd)
  intro z hz
  rw [TargetCone.eq]
  exact Cone.shift land (hz.trans (by tfast)) (by decide) (by decide)

end

/-! ## Catching film hits -/

open ChamberSolution Report PhysicalLayer

section
variable [Scale] [Params]

section
variable [Capacity] [Inner] [Final] [Router] [Report] [Film]

/-- Identification of the guard film in both eras. -/
class Exposure : Prop where
  early : ∀ t ∈ Icc ChargingGeometry.entry seam, Film.atTime t = (left Final.prompt).shell 0 t
  late : ∀ t ∈ Icc seam Slot.last, Film.atTime t = (right Final.prompt).promote.shell 0 t
end

private theorem entire : Icc ChargingGeometry.entry Slot.last ⊆ hours :=
  fun _ ht => ⟨Or.inl ht.1, Slot.le_mem_collar ht.2⟩

end

theorem exposure_step :
    WStep (FarApart PromptSet ChamberSolution.ReportLaw) (Film : Exposure) := by
  filter_upwards
  intros
  let a := Report.left Final.prompt
  let b := (Report.right Final.prompt).promote
  have h : a.shell 0 seam = b.shell 0 seam :=
    ((ReportLaw.news PromptSet.ok).aligned _
      ⟨⟨seam_first, seam_second⟩, zero_mem_disk⟩).shell
  let f : Film := ⟨fun t => if t ≤ seam then a.shell 0 t else b.shell 0 t⟩
  refine ⟨f, ⟨fun _ ht => ite_eq_left ht.2, ?_⟩⟩
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h'
  · exact (ite_eq_left le_rfl).trans h
  exact ite_eq_right h'.not_ge

section
wvariable Capacity JoinedLayer.Inner Final Router Annals MovingLoop.Wind Film

private abbrev phys := (Annals.layer Final.prompt).current (input Final.prompt)

private def Runs (a b : 𝓡) (C : ℝ) : Prop :=
  Cover phys Film.atTime a b C ∧ ∀ s ∈ uIcc a b, ∀ x ∈ Film.atTime s, Slot.clearance s x

private theorem runs_append {a b c C} (h : Runs a b C) (k : Runs b c C)
    (hb : b ∈ uIcc a c) : Runs a c (C * C) :=
  ⟨cover_append h.1 k.1 hb,
    fun s hs => (uIcc_subset_uIcc_union_uIcc hs).elim (h.2 s) (k.2 s)⟩

wvariable FromArchive Story Tock

private theorem part {I T D} (g : Headlines Final.prompt I T D) (k : I ⊆ hours)
    {a b} (i : uIcc a b ⊆ I)
    (e : ∀ s ∈ uIcc a b, Film.atTime s = T.shell 0 s) :
    Runs a b parcelCost := by
  constructor
  · apply cover_carries
    · have d := (i.trans k).trans Tock.archive
      exact (Story.passage.reg.mono (prod_mono d (Subset.refl _))).congr
        (fun _ h => congrFun (FromArchive.shows.flow (k (i h.1))).symm _)
    intro s t st z hz
    rw [e s (st left_mem_uIcc)] at hz
    obtain ⟨x, hx, hxs, m, h⟩ := g.stable (st.trans i) hz
    exact ⟨x, hx, hxs, fun r hr => (e r (st hr)).symm ▸ m r hr, h⟩
  · intro s hs x hx
    rw [e s hs] at hx
    exact g.clear hx

end

open Transfer

theorem catch_step :
    WStep (Exposure ReportLaw PromptSet Story Tock
      Guard.Shell Recorded FromArchive Parking FarApart) (: Catch) := by
  filter_upwards
  intros
  have starts := entry_seam.le
  have ends := (seam_onset.trans Slot.onset_lt_last).le
  -- The two cover costs are negligible even after composition.
  have whole : Runs ChargingGeometry.entry Slot.last (parcelCost * parcelCost) := by
    refine runs_append ?_ ?_ (mem_uIcc_of_le starts ends)
    · apply part (ReportLaw.news PromptSet.ok).leftHead first_hours <;> rw [uIcc_of_le starts]
      · exact ord_first.out entry_first seam_first
      exact Exposure.early
    · apply part (ReportLaw.news PromptSet.ok).rightHead second_hours <;> rw [uIcc_of_le ends]
      · exact fun _ h => ⟨Or.inl h.1, Slot.le_mem_collar h.2⟩
      exact Exposure.late
  constructor
  intro t y ht hy
  obtain ⟨x, g, e⟩ := whole.1 (Icc_subset_uIcc ht) hy
  have safe (s) (hs : s ∈ Icc ChargingGeometry.entry Slot.last) : Slot.clearance s (x s) :=
    whole.2 s (Icc_subset_uIcc hs) _ (g.mem s (Icc_subset_uIcc hs))
  have le : parcelCost * parcelCost ≤ large 270 := by trop []
  refine ⟨_, x, ⟨g.traj.mono Icc_subset_uIcc, g.stable.weaken le, g.reverse.weaken le, ?_⟩, e,
    fun s hs => (safe s hs).1.trans (by trop [])⟩
  intro s hs
  rw [VGap, phys, ← FromArchive.shows.flow (entire hs)]
  refine gap_page ⟨Parking.time.2.trans hs.1, hs.2⟩ ((safe s hs).1.trans (by tfast)) ?_
  rcases le_total s 1 with h | h
  · exact Or.inl h
  right
  have d := norm_mono (div_nonneg Slot.rStar_pos.le (by norm_num)) ((safe s hs).2 h)
  rw [norm_cmag] at d
  trop [d]

end HarmonicTransfer.Guard

end

end OAI.MathematicalPhysics.NavierStokes
