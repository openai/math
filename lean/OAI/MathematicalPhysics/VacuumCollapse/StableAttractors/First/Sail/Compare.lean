module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseRealizes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleGeometry
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohPrelude
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovSpectrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Curvature
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Cruise
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionWheelAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Crossing.Rides
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessAction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeSkyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.IsHorizon
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment

-- end internal

/-!
# Corrected comparisons and curvature tests

D13 (see also [V] B3.6, C8.5), after local correction,
line moments and stick averaging:
* Rides gives the comparison criterion of Bridge.
* Here `visit` uses it to transfer from macro to vacuum-level geometry.
* Then horizon curvature signs complete the geometry tests.
Main theorem `compare`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail

set_option autoImplicit false

-- begin internal

namespace Crossing
open scoped Dominance

/-! ## Uniform transfer from the cycle

`CanCross` says at the current choice of trial parameters, bank is
high enough: passing the ray tests ensures we can transfer geometry
(including the marking). To see this usually holds, use `wheel_bundle`
with trial prefix fixed. On any sequence sending bank and period
to infinity, we have exactly the setup of Bridge on each side.
-/

open Filter Cyl Ray Set Stage Sticks
open scoped Accelerate FastAdditive

def CanCross [Cut] [Trial] :=
  ∀ u ∈ cube, ∀ g c, Scene g c period →
    (∀ s, Sails (toPair (wheel u).g s) (g s) (c s) bank) →
    0.96 < well ∧ ∃ H m, Visit g H m u (wheel u) well

lemma can_cross [cut : Cut] : UsuallyT CanCross := by
  apply lastly
  apply Eventually.mono wheel_bundle
  intro tr bundle b p hb hp
  have pack := bundle b p hb hp
  refine Ev.forall_imp.mpr fun u hu =>
    Ev.forall_iff.mpr fun g => Ev.forall_imp.mpr fun c scene => Ev.imp_iff.mpr fun sails => ?_
  have pass := pack.transfer hu scene (by
    intro t G twin
    have bridge (s : Side) (o : ℋ ℝ)
        (met : MetCmp 10 (toPair (@wheel cut (last b p) u).g s) o (G s)) :
        Bridge (toPair (@wheel cut (last b p) u).g s) (g s) (c s)
          (fun [Cur] => @bank (last b p)) o (G s) :=
      ⟨tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hb),
       sails.mono (fun h => h s),
       fun x hx => (twin.good.good s x hx).of_le (by decide),
       met.of_le (by decide)⟩
    have left := bridge _ _ twin.left
    have right := bridge _ _ twin.right
    exact ⟨left.weak, right.weak, fun _ ho _ n => left.spin ho n⟩)
  evt [pass]
  rw [well_last]
  exact ⟨pack.well.1, pass⟩

attribute [local instance] Run.curr

/-- At high frequencies we can cross: we pass the tests on both sides. -/
theorem visit [Cut] [Run] [Stage] :
    Ev (0.96 < well ∧ ∃ H m, Visit (toPair actual) H m knob deck well) := by
  have cross := Run.ap (P := CanCross) can_cross
  have side_ok (s : Side) : Ev (∃ c,
      Cyl.Periodic (toPair actual s) period ∧ Corr.Regular (10 * Cut.M) c ∧
      Corr.Periodic c period ∧
      Sails (toPair deck.g s) (toPair actual s) c bank) := by
    let : Cylinder := ⟨s⟩
    obtain ⟨c, hc⟩ := rig_exists
    evt [hull_per, hc.regular, hc.periodic, sails hc] with a b d e
    exact ⟨c, a, b, d, e⟩
  evt [cross, knob_ok, actual_good, Cycle.sides side_ok] with f u g h
  choose c p r a b using h
  exact f knob u _ c ⟨g, p, r, a⟩ b

/-!
## Signs of curvature on the mark

Use its horizon generator segment on the stick scale. This is where
brightness in `Visit` and the line-moment spectrum meet. For broadcast,
move just inside at a point of strict sign.
-/

variable [Cut]

section Mark

variable [Trial] {g : Pair} {H : Side → Horizon} {m : Mark}
    (st : StationOpt Cut.M alpha period g H m)
include st

lemma orbit : IsOrbit (g .inner) period m.orbit := by
  obtain ⟨_, ns, -⟩ := st.ns
  exact ns.north

lemma inside (t : ℝ) : m.x t ∈ tube 1 :=
  (st.mark.clearance t).2.le.trans (by norm_num)

def flash (m : Mark) (d : ℝ) : Leg := ⟨0, d, dir (m.ray 0)⟩

lemma valid_flash (d : ℝ) : Valid (g .inner) (flash m d) := by
  have o := orbit st
  have s : Segment (g .inner) 0 d (m.orbit.p 0) (tube 1) :=
    ⟨o.flows _ _, fun r _ => by rw [o.flow]; exact inside st r⟩
  exact ⟨freq_dir (Ray.freq_pos.mp (o.freq_pos 0)), s.to_dir⟩

lemma event_flash (d t : ℝ) :
    event t (route (g .inner) (flash m d) t) = m.x t := by
  have := congrArg (event t) ((orbit st).dflow 0 t)
  exact this

end Mark

/-- Transfer the curvature signs by naturality and get broadcast:
just inside the horizon, Kretschmann remains nonzero at some point,
which then can send a signal thanks to the center/cone properties. -/
lemma upgrade [Trial]
    {g : Met} {H : Side → Horizon} {m : Mark}
    (st : StationOpt Cut.M alpha period (toPair g) H m)
    (bi : BiAttractor (toPair g) H)
    (cones : CenterCones (toPair g) H)
    (tests : Signs g (pun .inner ∘ m.x)) :
    StationGeo Cut.M alpha period (toPair g) H m := by
  have r (x : X 4) : MetricAt 11 g (pun .inner x) :=
    (temporal_of_good st.good (pun_ne_zero .inner x)).metricAt.lower
      (by exact_mod_cast show 11 ≤ 4 * Cut.M by have := Cut.hM; omega)
  have det t := pun_det .inner (tube_subset_chart (inside st t))
  have k t := kretsch_pull ((r _).lower (by decide)) (pun_cAt _ _ _) (det t)
  have signs : Signs (phys ell (toPair g) .inner) m.x := by
    rw [phys_toPair]
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, z, hz⟩ := tests
    exact ⟨⟨x, by rw [k]; exact hx⟩, ⟨y, by rw [k]; exact hy⟩,
      z, HasWitness.pull hz (r _) (pun_cAt _ _ _) (det z)⟩
  refine ⟨st, signs, ?_⟩
  rw [phys_toPair] at signs ⊢
  obtain ⟨t, kt⟩ := signs.pos
  have d := ((r _).pull (pun_cAt _ _ _) (det t)).lower (by decide : (2 : ℕ∞) ≤ 11)
  have k := (kretsch_reg (k := 0) d.reg d.det).continuousAt
  obtain ⟨x, ⟨-, hx⟩, kx⟩ := (((st.horizon .inner).frequently_gap_neg
    (st.mark_gap t).le).and_eventually (k.eventually (lt_mem_nhds kt))).exists
  obtain ⟨s, hs⟩ := (cones.eventually_ch bi hx).exists
  exact ⟨x, s, ne_of_gt kx, hx, hs⟩

variable [Run] [Stage]

local instance : Cylinder := ⟨.inner⟩

variable {H : ℋ (Side → Horizon)} {m : ℋ Mark}
    (vis : Ev (Visit (toPair actual) H m knob deck well))

include vis

lemma flash_ride :
    ∃ r : Ride, Ev (∀ t, (r.z t).1 = m.x (spanTime * t)) := by
  have h : Ev (Valid hull (flash m spanTime)) :=
    vis.mono fun v => valid_flash v.opt _
  obtain ⟨r, hr⟩ := valid_ride (x := 0) h (by
    evt []
    rw [zero_add]
    exact Icc_subset_uIcc)
  refine ⟨r, ?_⟩
  evt [vis, hr]
  intro t
  rw [← hr]
  simpa [stick] using! event_flash vis.opt spanTime (spanTime * t)

lemma brilliant :
    Spectrum.Bright N (spectrum deck) (pun .inner (m.x 0)) := by
  obtain ⟨p, hp, hb⟩ := Ev.exists_and.mp
    (vis.mono fun v => v.bright _ (v.opt.mark_gap 0))
  refine spectrum_bright (wheel_background knob_ok) (bank_wheel knob_ok)
    (.all (pun_ne_zero _ _)) (ξ := p) ?_ ?_
  · have e : Ev (len p = 1) := hp
    dominance only [e, Ev.all (len_le p), Ev.all (norm_le_len p)]
  · change Ev (bank⁻¹ < Red.bright (wheel knob) (pun .inner (m.x 0)) p) at hb
    dominance only [hb, N_bank, Ev.all bank_pos]

/-- Curvature signs and witness in punctured coordinates.
Use a stick on the orbit. Its starting point is bright; after rescaling
to wavelength scale it is close to a line, thanks to ride shape
and the behavior of the coordinate change on such scales. -/
lemma tests : Ev (Signs actual (pun .inner ∘ m.x)) := by
  let x : ℋ (X 4) := pun .inner (m.x 0)
  let z : ℋ (ℝ → X 4) := fun t => pun .inner (m.x (spanTime * t))
  obtain ⟨r, hr⟩ := flash_ride vis
  let := r
  let y : ℋ (X 4) := beam (path 0) Ride.step
  have close (t : ℋ ℝ) (ht : Ev (t ∈ Ioo (0 : ℝ) 1)) :
      Tiny ((N.val / len x) • (z t - x) - t • y) := by
    have : Ev (∃ a : I, (a:ℝ) = t) := by
      evt [ht]
      exact ⟨⟨t, ht.1.le, ht.2.le⟩, rfl⟩
    obtain ⟨a, ha⟩ := Ev.exists_iff.mp this
    have near := beam_close tiny_zero (w := 0) (by dominance only) a
    simp only [add_zero] at near
    apply near.congr
    evt [hr, ha]
    have ptr (u : I) : path u = m.x (spanTime * u) := hr _
    rw [show beam (path 0) 0 = 0 by simp [beam], zero_add]
    unfold y x z span
    rw [ptr, ptr, ha]
    rw [show ((0:I):ℝ) = 0 from rfl, mul_zero]
    rfl
  have hx : Ev (x ≠ 0) := .all (pun_ne_zero _ _)
  have signal := Spectrum.curvature (m := deck.g) (g := actual) (z := z)
    Stage.ok.line (spectrum_regular (wheel_background knob_ok))
    hx (brilliant vis) (deck_safe hx)
    (.all (funext (spectrum_k _ _))) (.all (spectrum_pol _ _))
    (fun _ hp => (deck_sym hp).lower le_top) (fun _ hp => (wave_sym hp).lower le_top)
    (by
      intro p hp
      obtain ⟨b, hb, hp⟩ := match_wave hp
      exact ⟨b, hb, hp.lower (by
        exact_mod_cast Nat.le_trans (by decide : 11 ≤ 1000) high_large)⟩)
    (beam_step (halo 0)) close
  evt [signal]
  obtain ⟨⟨a, -, ha⟩, ⟨b, -, hb⟩, c, -, hc⟩ := signal
  exact ⟨⟨spanTime * a, ha⟩, ⟨spanTime * b, hb⟩, spanTime * c, hc⟩

omit vis in
theorem done : Ev (0.96 < well ∧ ∃ H m,
    Visit (toPair actual) H m knob deck well ∧
    StationGeo Cut.M alpha period (toPair actual) H m) := by
  obtain ⟨hw, hv⟩ := Ev.and_iff.mp visit
  obtain ⟨H, hv⟩ := Ev.exists_iff.mp hv
  obtain ⟨m, hv⟩ := Ev.exists_iff.mp hv
  evt [hw, hv, tests hv] with hw hv t
  exact ⟨hw, H, m, hv, upgrade hv.opt hv.bi hv.cones t⟩

end Crossing

-- end internal

open Cyl
attribute [local instance] Run.curr

/-- Order below which we demand arbitrarily close approximation in the
last-step vacuum smoothing. -/
@[expose] public def fixed [Cut] := 100 * Cut.M

/-- The D13 transfer step. The same argument applies to a high-regularity
metric sufficiently close to the output of D12. -/
public theorem compare [Cut] [Run]
    {u : ℋ (X 4)} {c : ℋ Cell} {a g : ℋ Met} (hu : Ev (u ∈ cube))
    (h : Realizes u c a)
    (rs : Ev (c.g.Symm)) (sym : Ev (g.Symm))
    (reg : Ev (Gear.Has per fixed g))
    (close : Ev (Gear.Bd per fixed (g-c.g) (freq^(-(10:ℝ))))) :
    Ev (0.96 < well ∧ ∃ H m,
      Visit (toPair g) H m u (wheel u) well ∧
      StationGeo Cut.M alpha period (toPair g) H m) := /-impl-/ by
  let : Stage := ⟨u, c, a, g, hu, h, rs, sym, reg, close⟩
  exact Crossing.done

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail
