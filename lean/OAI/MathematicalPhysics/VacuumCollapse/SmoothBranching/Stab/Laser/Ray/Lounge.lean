module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Layout.IVPoleWakes
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.PoleSelection
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.WebProof

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Lounge

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Reserving passive wakes

The periodized old sights for every passive ray stay away from old
dirt and away from the closed active collisions. Thus we can plan to
reserve them through the shutter. Sight transfers. The finite trip
through the crossing is stable using weak geometry of the fakes.
-/

set_option autoImplicit false

noncomputable section

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Laser
  Stabilization.Branching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray.Lounge

open SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port Stabilization.Branching.Stab.Port.Control Bichar Ultra Stabilization.Branching.Cal Geometry Filter Set
open scoped Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Trip transfer -/

def porch := {x | radius x < 0.12}

lemma porch_sub : porch ⊆ shell 0 Sector.R :=
  (show porch ⊆ chamber from fun _ hx => lt_trans hx (by norm_num : (0.12 : ℝ) < 0.134)).trans chamber_sub

variable {φ : Farm} {R : ℝ} {s : Shell} {z : Sky} {t : ℝ}

lemma to_fake (n : Nav φ R s z) (h : Through s.i porch z.t z.phase t) :
    Through s.fi porch z.t z.phase t ∧
      atTime s.fi z t = atTime s.i z t := by
  have a (u) (hu : u ∈ uIcc z.t t) :=
    n.vi.fake.mp (via_at ((h.sub hu).mono porch_sub))
  have b := a t right_mem_uIcc
  exact ⟨⟨b.through.lives, fun u hu =>
    show atTime s.fi z u ∈ porch by
      rw [show atTime s.fi z u = _ from at_via (a u hu)]
      exact h.mem u hu⟩, at_via b⟩

lemma from_fake (n : Nav φ R s z) (h : Through s.fi porch z.t z.phase t) :
    Through s.i porch z.t z.phase t ∧
      atTime s.i z t = atTime s.fi z t := by
  have a (u) (hu : u ∈ uIcc z.t t) :=
    n.vi.fake.mpr (via_at ((h.sub hu).mono porch_sub))
  have b := a t right_mem_uIcc
  exact ⟨⟨b.through.lives, fun u hu =>
    show atTime s.i z u ∈ porch by
      rw [show atTime s.i z u = _ from at_via (a u hu)]
      exact h.mem u hu⟩, at_via b⟩

lemma exits (n : Nav φ R s z) (hz : radius z.1 < φ.rho) (ht : z.t < t)
    (h : Through s.fi porch z.t z.phase t)
    (gap : 0 < s.sheet.gap (atTime s.fi z t)) :
    Pigment.Exits φ s t z := by
  obtain ⟨a, eq⟩ := from_fake n h
  refine ⟨hz, n.beam.sight, ht, fun u hu => ?_, ?_⟩
  · rcases le_total z.t u with le|le
    · exact a.sub (mem_uIcc.mpr (.inl ⟨le, hu⟩))
    have b := n.vi.past le
    refine ⟨b.lives, fun v hv => (n.gap_small (n.gap_past (via_at (b.sub hv)) ?_).le).trans
      (by norm_num)⟩
    rw [uIcc_of_ge le] at hv
    exact hv.2
  · rwa [← eq] at gap

variable [SiteCore] [HeaderFace] [BeamAPI] [Sector.API] [Sheet.BasinAPI]
    [Sheet.GentleTransferAPI] [ChangeAPI]
variable {b : Hy Shell} {c ci : Hy Corr} (w : HeaderLimit φ R b c ci s)
include w

omit [BeamAPI] [Sector.API] [Sheet.BasinAPI] [Sheet.GentleTransferAPI] [ChangeAPI] in
lemma transfer_gap {x : V 4} {u : Hy (V 4)} (hg : 0 < s.sheet.gap x) (hu : Near (𝓝 x) u) :
    Ev (0 < b.sheet.gap u) := by
  have hn := rad_pos_iff.mp (lt_trans (by norm_num)
    ((w.seed.front.band _ _).1.trans (sub_pos.mp hg)))
  have ha := (Smoke.space hu).map (contDiffAt_angle (k := 0) hn).continuousAt
  exact ((Smoke.radius hu).sub (w.smoke_r (Smoke.time hu) ha (rad_angle _))).ev
    (eventually_gt_nhds hg)

lemma transfer (n : Nav φ R s z) (hz : radius z.1 < φ.rho) (ht : z.t < t)
    (h : Through s.i porch z.t z.phase t) (hg : 0 < s.sheet.gap (atTime s.i z t))
    (reserve : Reserves b (ink φ s z.1 z.2))
    {p : Hy Sky} (hp : Near (𝓝 z) p) {u : Hy ℝ} (hu : Near (𝓝 t) u) :
    Ev (Pigment.Exits φ b u p) := by
  have tube := (Smoke.radius hp.fst).ev (eventually_lt_nhds hz)
  have d := Cal.Drift.mk w n.beam.sight hp.fst hp.snd (tube.mono fun h => h.le)
  have be := d.beam n.beam (d.sight reserve)
  obtain ⟨a, eq⟩ := to_fake n h
  rw [← eq] at hg
  have time := Smoke.time hp.fst
  have init := (show Tendsto id uf uf from tendsto_id).prodMk (time.tendsto.prodMk_nhds
    (((Smoke.space hp.fst).tendsto.prodMk_nhds hp.snd.tendsto).prodMk_nhds hu.tendsto))
  have op : IsOpen porch := isOpen_lt cont_radius continuous_const
  have sub : porch ⊆ {x | rad (sp x) < 0.14} :=
    fun _ hx => lt_trans hx (by norm_num : (0.12 : ℝ) < 0.14)
  have thru := init.eventually (w.weak_fi.eventually_through_sets (W := fun _ => porch)
    (a.mono sub) (fun _ hv => tendsto_snd.eventually (op.mem_nhds (a.mem _ hv))))
  have near := (w.weak_fi.flow (_, _, _) (a.mono sub)).tendsto.comp init
  have gap := transfer_gap w hg (Smoke.point hu near.fst_nhds)
  filter_upwards [w.header, be, tube, time.ev_lt hu ht, thru, gap]
    with _ head be hz' lt through hg
  exact exits ⟨Atlas.of_header head, be⟩ hz' lt through hg

omit w

/-! ## Apply transfer to passive wakes -/

omit [SiteCore] [HeaderFace] [BeamAPI] [Sector.API] [Sheet.BasinAPI]
    [Sheet.GentleTransferAPI] [ChangeAPI] in
lemma shift {n} (f : Fleet n) (k : ℤ) {x}
    (h : x + f.step k ∈ closure f.collision) : x ∈ closure f.collision := by
  have maps : MapsTo (· + f.step (-k)) f.collision f.collision := by
    rintro _ ⟨i, j, hy⟩
    exact ⟨i, j + -k, by rwa [Fleet.step_add, add_sub_add_right_eq_sub]⟩
  simpa only [Fleet.step_neg, add_neg_cancel_right] using
    maps.closure (continuous_id.add continuous_const) h

variable [Base] [Layout] [Laser.Plan] [Fill.Rim] [Requested]

public theorem wakesAPI [HeaderWeak] [LensAPI] [SimulAPI]
    [SiteData] [Stage] [StoryAPI] [RenderBaseAPI] [Layout.ClearanceAPI] :
    Layout.WakesAPI where
  run {e} he := by
    obtain ⟨_, r⟩ := admission he
    let S := (Base.show0 e).site.shell
    let z := Layout.spot e
    have head := (RenderBaseAPI.rendered he).bare.story.posture.header
    refine ⟨⋃ i, wake e.farm S (z i).1 (z i).2, ?_, ?_⟩
    · refine {
        closed := isClosed_iUnion_of_finite (fun i => wake_closed head r.nav.beam.sight)
        periodic := ?_
        clears := disjoint_left.mpr ?_
        clean := disjoint_left.mpr ?_
      }
      · rw [← r.route.period_eq]
        intro x
        simp only [mem_iUnion]
        exact propext (exists_congr fun _ => iff_of_eq (wake_periodic x))
      · intro x hx d
        obtain ⟨i, j, y, hy, rfl⟩ := mem_iUnion.mp hx
        have a := r.center_clear (i := i) (r.nav.chamber_iff.mpr ⟨hy.1,
          hy.2.trans_lt (r.route.small.trans (by norm_num))⟩)
        rw [show S.P = _ from r.route.period_eq] at d
        exact a (closure_mono subset_union_left (shift _ j d))
      · intro x hx
        obtain ⟨i, j, y, hy, rfl⟩ := mem_iUnion.mp hx
        exact fun d => (r.nav (i := i)).vi.clean hy.1 ((per_tick r.route.periodic_dirty j y).mp d)
    · intro b c ci lim hr i p hp
      have g := Layout.ClearanceAPI.clearance he i
      have lt : (z i).t < (z i).t + Layout.duration e i := lt_add_of_pos_right _ g.pos
      refine transfer lim r.nav r.strict lt ?_ g.exit (hr.subset ?_) hp
        ((Smoke.time hp.fst).add (.const _))
      · exact ⟨g.lives _ le_rfl, fun u hu =>
          (g.seat u (by rw [uIcc_of_le lt.le] at hu; exact hu.2)).self_of_nhds.radius.trans
            (by norm_num : (0.11 : ℝ) < 0.12)⟩
      · exact fun _ hx => mem_iUnion.mpr ⟨i, 0, _, hx, by simp⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Ray.Lounge.wakesAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Lounge
