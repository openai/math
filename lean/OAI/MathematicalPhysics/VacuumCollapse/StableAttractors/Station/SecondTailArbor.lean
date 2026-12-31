module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Veil
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Tip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.LinOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Velocity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Rider -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.OrbitHistory -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.CropBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Wedge upgrade at stations: applications for tip steering

Here the "Loft" calculus for the wedge upgrade gets used locally at deck
tips (for the PBH argument). We work at ordinary
gauge. Besides justifying the models, there are two rather
different things to do:

* Localised forcing estimate (`Roof.local_est`): given regular + deep
  splitting of the linear tail respecting the moving-chart correction,
  jet agreement and the slot equations (NO linearised wave equation
  assumed), infer the corresponding split for the linearised wave
  output at slightly weaker depth. Depth here is PBH's local notion. The
  regular variation is smooth (all finite jets) at fixed axis points,
  hence has bounded finite jets on approach there. This suffices to
  bring `Swing`, the costly replay-with-exact-rates setting, to bear.
* Slot and axis high regularity in actual linear orbits, now even
  allowing speed variations (`Good.jets_linOrbit`). Uses spectral data promotion
  and the raw core part of upgrade, **not** linearised cusp replay.
  This works since there is no need here to propagate variations on
  the packet cone: only unweighted regularity and representation of
  jets on the core.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

open Filter Topology

open Wedge Cyl ER Set Aug Gauge Tail Tail.Loft
open Source (Config)
open scoped Accelerate

/-! ## Tip neighbourhoods

Roof: move to one larger wedge so the original spots have access to the
full germ assertions of Loft, including at the boundary.
Also: translating convergence into ordinary symbols.
-/

variable {c : Config} [c.Ready] {s : Station c} {D : Drum}

@[expose] public section

abbrev alcove (s : Station c) (D : Drum) : Loft c :=
  ⟨ordinary, s, D, s.deckPlay D⟩

lemma Deck.court (h : s.Deck D) : (s.alcove D).Good :=
  ⟨h.nominal, h.good⟩

structure Roof (s : Station c) (D E : Drum) : Prop extends s.Deck D where
  reach : Thicker D E
  wide : (s.alcove E).Good

lemma Deck.roof (h : s.Deck D) : ∃ E, Roof s D E := by
  obtain ⟨E, ht, he⟩ := h.thicker
  exact ⟨E, h, ht, he.nominal h.good (ht.fitsLow h.fits), h.good⟩

end

-- begin internal

abbrev Point (s : Station c) (D : Drum) := (s.alcove D).unit.pool.Spot

def widen (z : Point s D) (E : Drum) : Point s E :=
  ⟨z.ref, z.x, z.pos, z.lit, z.cold, z.time⟩

lemma Roof.exact_wide {E : Drum} (h : Roof s D E) (z : Point s D) (hz : z.Closed) :
    Actual (s.alcove E).unit (widen z E) :=
  h.wide.unit_scene.actual
    (Ev.mono (h.court.unit_scene.closed z hz) fun g => h.reach.strict g.2)

variable {t : ℝ} {z : Point s D}

namespace Deck
open StableAttractors.Extensions
open scoped EvRW VDom
variable (h : s.Deck D)
include h

lemma between (ht : Cv z.t t) {y : ℋ (X 4)} (hy : Chord z y) : Cv y (X.cons t focus) := by
  have g : Cv z.y (X.cons t focus) :=
    Cv.congr_ev (ht.xcons (h.court.unit_scene.focus_cv z)) (Ev.all (X.cons_tail z.y))
  exact cv_segment (ht.xcons cv_const) g hy

/-- Convert depth between PBH and comoving tests; it suffices to prove the
desired gain at the latter, for closed spots at bounded times. -/
lemma promote {m n : ℝ} {v f : TenF} (hv : PBH.Deep D m v)
    (go : ∀ t (z : Point s D), Cv z.t t → z.Closed →
      SoftAt z ⊤ v (z.d ^ m) → SoftAt z ⊤ f (z.d ^ n)) :
    PBH.Deep D n f := by
  intro t y hy yc
  have g := h.court.unit_scene
  have a : Ev (y ∈ (s.alcove D).unit.S.active ∩ D.punct) := by
    evt [yc, g.slow.zone] with y e
    refine ⟨⟨?_, y.1.2⟩, y.2⟩
    rw [e]
    exact h.sound.band_subset_cove (by linarith only [h.sound.tail_small]) y.1
  have c : Cv (D.ρ y) 0 := by
    simpa [Drum.ρ_axis] using hy.post h.sound.ρ_reg.continuous.continuousAt
  have d : ¬ ordinary.Dom (1 : ℋ ℝ) (D.ρ y) := by vdom [cv_zero_iff.mp c]
  obtain ⟨z, hz, p, x, e, j, _⟩ := g.make_spot (Ev.all trivial) a d
  have tc : Cv z.t t := by
    have hh := hy.post ((continuous_apply 0).continuousAt)
    exact hh.congr_ev (e.mono fun r => r.symm)
  have q : SoftAt z ⊤ v (z.d ^ m) := by
    unfold SoftAt
    evrw [p, x, j]
    apply g.slow.to_box a
    exact (hv t y hy yc).cost (fun i => by change ordinary.Dom _ (1 * _); simpa using Dom.refl)
  have u := go t z tc hz q
  unfold SoftAt at u
  evrw [p, x, j] at u
  simpa only [Drum.boxMap, Function.comp_apply, com_uncom] using!
    (unbox_drift g.slow a).fits_one.postSym u

end Deck

-- end internal

/-! ## Localised tip accounting

Fixed station versions of the following Loft fields:
* `root` = lab core
* `ground` = A
* `changeTail` = drem (linear remainder)
* `bill` = invoice (actual linear equation)
* `coupon` = credit (the charge on the regular core)
-/

open scoped ContDiff

@[expose] public section

def root (s : Station c) (D : Drum) := s.orbit.phi '' D.core

section
variable (s : Station c) (E : Drum) (x : Run c ℝ) (a : TenF)

abbrev ground : TenF := extend (s.root E) s.orbit.g
abbrev changeTail :=
  carry s.orbit x s.orbit.g x.g - dcusp s.orbit 0 x - carry s.orbit x (s.ground E) a
abbrev coupon : TenF :=
  carry s.orbit x (s.orbit.par.base.F (s.ground E)) (s.orbit.par.base.linF (s.ground E) a)
abbrev bill := s.orbit.par.base.linF s.orbit.g x.g ∘ s.orbit.phi

end
end

variable {E : Drum} {x : Run c ℝ} {a : TenF}

-- begin internal

lemma regular_periodic (h : (s.alcove D).Good) {f : TenF} (hf : Cyl.Periodic f s.L) :
    Cyl.Periodic (extend (s.root D) f) s.L := by
  have tr : Repairable (s.root D) := Ev.const_iff.mp h.repair_core.1
  refine tr.periodic (fun y => ?_) hf
  have hb := h.station.host.solves.charts
  have e : s.root D = s.orbit.psi ⁻¹' D.core := hb.homeo.image_eq_preimage_symm _
  have v : s.orbit.psi (y + X.cons s.L 0) = s.orbit.psi y + X.cons s.L 0 := by
    simpa using! hb.psi_shift 1 y
  rw [e, mem_preimage, mem_preimage, v]
  have hp : Cyl.Periodic D.r s.L := Ev.const_iff.mp h.periodic
  simp [Drum.core, Drum.cutAt, Drum.below, Drum.full, Drum.rel, Drum.v, Drum.θ,
    hp (s.orbit.psi y), Cyl.tube, Cyl.rad]

-- end internal

public section
variable (h : Roof s D E)
include h

lemma Roof.smooth : ContDiff ℝ ∞ (ground s E) := /-impl-/
  contDiff_iff_contDiffAt.mpr fun y => UCAt.cAt (h.wide.A_sym y).uc

lemma Roof.core_eq {x : X 4} (hx : x ∈ D.wedge ∩ D.punct) (hl : D.v x ≤ D.lo (D.θ x)) :
    ground s E (s.orbit.phi x) = s.orbit.g (s.orbit.phi x) := /-impl-/ by
  have e : E.v x ≤ E.lo (E.θ x) := by
    obtain ⟨r, p, q⟩ := h.reach.same
    simpa [Drum.v, Drum.lo, Drum.θ, Drum.rel, r, p, q] using hl
  have hy : x ∈ E.core := Ev.const_iff.mp (h.wide.below_core.mono fun g =>
    g x (interior_subset (h.reach.strict hx)) e)
  exact Ev.const_iff.mp ((h.wide.agree_core s.orbit.g).mono fun g => g ⟨x, hy, rfl⟩)

lemma Roof.periodic : Cyl.Periodic (ground s E) s.L := /-impl-/
  regular_periodic h.wide h.good.host.solves.periodic.g

end

namespace Roof
open scoped Dominance
variable (h : Roof s D E)
  (hj : ∀ t, JEq (s.orbit.ray t) (c.arity + 1) x.g a)
  (hl : ∀ t, HasDerivAt x.slots (s.orbit.linVelocity 0 x t) t)
  (hs : ContDiff ℝ ∞ x.slots)
  (ha : ∀ t, CAt ⊤ a (s.orbit.ray t))
include h hj hl hs ha

-- begin internal

lemma swing (ht : Cv z.t t) (hz : z.Closed) (hv : SoftAt z ⊤ (changeTail s E x a) (z.d ^ order c)) :
    Swing (s.alcove E).unit (widen z E) 1 0 x a where
  toActual := h.exact_wide z hz
  cue := h.wide.cue_zero
  speed := Ev.all rfl
  seats := (CvJet.fixed hs.contDiffAt ht).sym
  base _ hy := (CvJet.fixed (ha t) ((h.between ht hy).post
    (h.good.host.solves.charts.phi_reg _).continuousAt)).sym
  coherent := h.wide.mk_coherent
    (Ev.all (Eventually.of_forall fun t => ⟨(hj t).symm, hl t⟩))
  reg := Smooth.near (Plot.base hv.lift.aligned) 2

-- end internal

/-- Localised forcing estimate. -/
public theorem local_est (hd : PBH.Deep D (order c) (changeTail s E x a)) :
    PBH.Deep D (order c - 2) (bill s x - coupon s E x a) := /-impl-/ by
  refine h.promote hd fun t z ht hz hv => ?_
  -- At such a spot we can replay with Swing, so it's enough to estimate
  -- the wave operator on the remainder, immediate from the input depth.
  have g := h.swing hj hl hs ha ht hz hv
  let cost : ℋ ℝ := z.d ^ (order c - 2)
  have hp := z.d_pos
  have hb := d_small z
  refine Sym.cost ((g.balance (fee := cost) ?_).mpr ?_) (unit_cap (widen z E))
  · change (s.alcove D).G.Dom (1 * 1 ^ (3 * c.r) * z.d ^ (order c - 1))
      (z.d ^ (order c - 2))
    dominance only [hp, hb]
  have hv' : SoftAt (widen z E) ⊤ (changeTail s E x a) (z.d ^ order c) := hv
  have r := soft_freeze (f := (s.alcove E).desk.linF (s.alcove E).p.G (changeTail s E x a))
    ((g.soft_cribs _).linF (g.soft _) g.models_shifts hv'.lift)
  refine spot_congr (Sym.mono (g.harder r) ?_) ?_
  · change (s.alcove D).G.Dom (z.d ^ order c * 1 ^ 2 / z.d) (z.d ^ (order c - 2))
    dominance only [hp, hb]
  · evt [g.cut, g.reg, g.aligned (widen z E).y] with c r e
    filter_upwards [c, r, e] with y c r e using (e.linF c r).symm

end Roof

/-! ## Speed variations -/

/-- A speed variation, taken on a controlled orbit. For the neutral
steering obstruction. -/
public theorem Good.jets_linOrbit (hs : s.Good)
    {u : Feed ℝ} (hu : Source.Valid u.profile) (hf : u.force = 0)
    {x : Run c ℝ} (hx : s.orbit.LinOrbit u x) :
    ContDiff ℝ ∞ x.slots ∧
    ∃ g : ER.TenF, ContDiff ℝ ∞ g ∧ Cyl.Periodic g s.L ∧
      ∀ w : List (Fin 4), w.length ≤ c.W → ∀ t,
        pds w x.g (s.orbit.ray t) = pds w g (s.orbit.ray t) := /-impl-/ by
  -- Orbit bound on original cylinder
  have ha : s.orbit.Admits (workHi c) u :=
    ⟨⟨hu, by rw [hf]; exact ⟨0, CBd.zero⟩⟩, Or.inr hs.tune⟩
  obtain ⟨_, ho⟩ := hx.some_orbit_bound hs.host ha
  obtain ⟨slots, body, slice⟩ := orbit_low (Ev.all hs.host) (Dom.const _)
    (Ev.all hx) (Ev.all ha) (Ev.all ho)

  -- Enter a deck fitting the speed input
  obtain ⟨D, hd, _, fit⟩ := hs.exists_deck_for hu
  let B := s.alcove D
  have prices : B.Prices univ 1 1 :=
    ⟨Ev.all Past.univ, Ev.all le_rfl, hd.court.unit_envelope⟩
  have lin : B.Line univ 1 u x :=
    ⟨Ev.all (Play.Crop.lin DeckProof.subset_stage hx.lin), fun t _ => slots t,
      fun y hy => body y (hy.mono fun e => image_mono (fun _ a => a.1) (DeckProof.subset_lab _ e)),
      fun t _ => DeckProof.snap_deck (slice t)⟩
  have hp : B.Pilot univ 1 1 u x := by
    refine ⟨hd.court, hd.court.fresh, prices, ?_, lin, fun _ _ =>
      ⟨hd.court, hu.profile_sym _, hu.tail_contained _, Ev.all fit, Ev.all hu, Dom.const _⟩⟩
    rw [hf]
    exact fun _ _ => Sym.zero

  -- Extract smoothness and jet representation
  refine ⟨?_, _, ?_, regular_periodic hd.court hx.g, fun w hw t => ?_⟩
  · exact contDiff_iff_contDiffAt.mpr fun t =>
      UCAt.cAt (hp.slots_var (t := t) (Ev.all trivial)).uc
  · exact contDiff_iff_contDiffAt.mpr fun y =>
      UCAt.cAt (hp.relief.rep y (Ev.all trivial)).uc
  · exact Ev.const_iff.mp ((hp.var_ray (t := t) (Ev.all trivial)).mono fun g =>
      (g.jets w (by exact_mod_cast hw)).symm)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
