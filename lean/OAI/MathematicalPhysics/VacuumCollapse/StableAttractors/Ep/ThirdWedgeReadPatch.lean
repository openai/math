module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeStoveDraft -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Read-patch clearance

`readPatch` is a fixed sensor patch well inside the flat-station
horizon and off the axis. Get an **ordinary** margin into the played
wedges in an epoch, even after changing pose frame among those near
the epoch station. See `play_readPatch`; `wedge_readPatch`
(`WorldAPI`) applies this after tuning.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate

noncomputable section

open StableAttractors.Extensions
open scoped Dominance Tactic.Generic

open Set Wedge
open Cyl hiding radial

-- begin internal

open Station Station.Stove Source _root_.Filter Topology

def Patio [Epoch] [Cur] (r : ℝ) : Prop :=
  ∀ x ∈ readPatch, ∀ y, dist y x ≤ r → ∀ z, Nearby z → ∀ w, Nearby w →
    let q := unchart z y
    q ∈ tube 1 ∧ radial (chart w q) ≤ -r ∧ rimPatch < ‖X.tail q-focus‖

theorem patio : Usually (∃ r > (0:ℝ), Ev (Patio r)) := by
  generic epoch =>
    obtain ⟨A⟩ := demand% hearth
    have P := demand% flatStation_safePatch
    suffices ∃ b > (0:ℝ), Ev (Patio b⁻¹) by
      obtain ⟨_, p, h⟩ := this; exact ⟨_, inv_pos.mpr p, h⟩
    -- By saturation, test with infinitesimal radii.
    refine Wrap.cost (P := fun b => Patio b⁻¹) fun b hb => ?_
    have hb : Blow b := hb
    have r : Cv b⁻¹ 0 := cv_zero_iff.mpr (by dominance only [hb.big])
    simp only [Patio, Ev.forall_iff, Ev.imp_iff]
    intro x hx y d z hz w hw
    have small (u) (hu : u ∈ readPatch) : rad u < 1 :=
      (inside_small A.winds (P.inside u hu).2.1.le).trans (by norm_num)
    -- Take limits after a time-translation v by a multiple of the period.
    obtain ⟨n, p, c⟩ := Wrap.block A.winds.opt.pos (hx.mono fun i => (small _ i).le)
    let v : ℋ (X 4) := X.cons (n*flatStation.L) 0
    have hp : p ∈ readPatch := P.closed.mem_of_tendsto c (by
      evt [hx]; simpa [v] using (P.periodic.int_mul n (x-v)).mp (by simpa [v]))
    have cy : Cv (y-v) p := by
      refine Tendsto.congr_dist c ?_
      simp only [v, dist_sub_right]
      exact squeeze_zero' (Ev.all dist_nonneg) (d.mono fun h => (dist_comm _ _).le.trans h) r
    let q : ℋ (X 4) := unchart z y
    let a := flatStation.orbit.psi p
    have e : flatStation.orbit.phi a = p := A.winds.charted.right p
    have cq : Cv (q-v) a := ((A.asPrint hz).charts cy).2.val
    have cc : Cv (chart w q-v) p := by rw [← e]; exact ((A.asPrint hw).charts cq).1.val
    have m : Ev (chart w q ∈ tube 1) := by
      have h := cc.ev (show tube 1 ∈ 𝓝 p by
        rw [← mem_interior_iff_mem_nhds, tube_interior]; exact small p hp)
      simpa [tube_mem, rad, v] using h
    -- Radial test at the play image.
    have f := (A.cv n m cc).val.sub_const 0.25
    have t := (A.approx.close m).val
    have t' : Cv (radial (chart w q)-(A.f (chart w q)-0.25)) 0 :=
      cv_zero_iff.mpr (by dominance only [t, tiny])
    have cr : Cv (radial (chart w q)) (A.f₀ p-0.25) := by simpa using t'.add f
    have s := cr.eventually_lt r.neg (by
      simpa using (A.cert₀.lt p trivial (small p hp).le).mpr (P.inside p hp).2.1)
    -- Separation from the axis, since the limit already has it.
    have u : Cv (X.tail q) (X.tail a) := by simpa [v] using cq.xtail
    have o := rimPatchJump.cv.eventually_lt (u.sub_const focus).norm (by
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h => (P.inside p hp).2.2 ?_)
      have i : X.cons (p 0) focus = a := by rw [← h]; exact X.cons_tail a
      rw [Aug.Play.ray, i, e])
    evt [m, s, o, A.valid hw] with m s o h
    exact ⟨(Hearth.tube_iff h).mp m, s.le, o⟩

-- end internal

public theorem clearance_readPatch :
    Usually (∃ r : ℝ, 0 < r ∧ Ev (∀ x ∈ readPatch,
      radial x ≤ -r ∧ ∀ t, r ≤ dist x (station.orbit.ray t))) := /-impl-/ by
  generic epoch =>
    obtain ⟨r, p, h⟩ := demand% patio
    have R := demand% rims
    refine ⟨r, p, ?_⟩
    evt [h, R.near_station, R.inverse_chart R.near_station] with h z i
    intro x hx
    constructor
    · simpa [i.2 x] using
        (h x hx x (by simpa using p.le) _ z _ z).2.1
    intro t
    refine le_of_not_gt fun n => ?_
    have m := (h x hx (station.orbit.ray t) ((dist_comm _ _).le.trans n.le) _ z _ z).2.2
    rw [Aug.Play.ray, Aug.Play.phi, i.1, X.tail_cons, sub_self, norm_zero] at m
    exact rimPatch_pos.asymm m

public theorem play_readPatch :
    Usually (∃ r : ℝ, 0 < r ∧ Ev (∀ a ∈ levels, ∀ x ∈ readPatch, ∀ z, Nearby z →
      ∀ w, Nearby w →
        let D := play (Source.chart w) a
        Metric.closedBall x r ⊆ Source.chart z ''
          ((D.wedge ∩ D.punct) \ D.cove (20 * rimTail)))) := /-impl-/ by
  generic epoch =>
    obtain ⟨r, p, h⟩ := demand% patio
    obtain ⟨C, c⟩ := (demand% rims).point
    refine ⟨r, p, ?_⟩
    evt [h, c]
    intro a ha x hx z hz w hw D y hy
    obtain ⟨t, u, o⟩ := h x hx y hy z hz w hw
    have s : D.Sound := (c.play hw a ha).sturdy.toSound
    refine ⟨_, ?_, chart_unchart ((c.fits hz).valid _)⟩
    refine ⟨⟨?_, sub_ne_zero.mp (norm_pos_iff.mp (rimPatch_pos.trans o))⟩,
      fun m => o.asymm (s.cove_rel m)⟩
    refine ⟨⟨t, ?_⟩, fun n => (o.asymm n).elim⟩
    have apos : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
    exact sub_nonpos.mpr (u.trans ((neg_nonpos.mpr p.le).trans (mul_pos apos c.delta).le))

public theorem nearby_readPatch :
    Usually (∃ r : ℝ, 0 < r ∧ Ev (∀ a ∈ levels, ∀ x ∈ readPatch, ∀ z, Nearby z →
      Metric.closedBall x r ⊆ Source.chart z ''
        (((drum a).wedge ∩ (drum a).punct) \ (drum a).cove (20 * rimTail)))) := /-impl-/ by
  generic epoch =>
    obtain ⟨r, p, h⟩ := demand% play_readPatch
    refine ⟨r, p, ?_⟩
    evt [h, (demand% rims).near_station] with h n
    exact fun _ a _ x _ z => h _ a _ x _ z _ n

public theorem work_readPatch : Usually (Ev (∀ a ∈ levels, readPatch ⊆ work a)) := /-impl-/ by
  generic epoch =>
    obtain ⟨_, p, h⟩ := demand% nearby_readPatch
    obtain ⟨_, c⟩ := (demand% rims).point
    evt [h, c]
    intro a ha x hx
    rw [← (c.play c.station_near a ha).full]
    obtain ⟨y, i, e⟩ := h a ha x hx _ c.station_near (Metric.mem_closedBall_self p.le)
    exact ⟨y, i.1.1.1, e⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
