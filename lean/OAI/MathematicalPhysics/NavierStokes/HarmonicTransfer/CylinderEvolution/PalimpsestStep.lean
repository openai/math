module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pilot
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TheyMeet
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolution.Recorder
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RestoringAngularDependence

/-!
# Delivering the long flight to the archive

Given a flown route with the right string tension, take the scroll
and addendum into the archive, with properties required in
`Route.Palimpsest`. In particular we record a vacuum decomposition
at the level of physical fields, with dynamic jump correction recovered
by a field solver.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

-- Internal lemmas in a common ambient configuration.

noncomputable section

namespace HarmonicTransfer.CylinderEvolution
open Analysis.AsymptoticField Memory FiberEquations ChamberSolution ThroughLayer
open scoped FastPack FastFlight FastScroll

section

variable [Scale] [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]

/-!
## Recording families and overlap
-/

section

open Recorder

omit [EmissionCurve] [EmissionCurve.Props] in
theorem Song.disc_scroll {s : 𝓡 → Song} {l : 𝓡 → Launch} (hs : Disc s) (hl : Disc l) :
    Disc (fun z => Song.scroll (l z) (s z)) :=
  Disc.prodMk (Story.disc_via (ground.restrictScalars 𝓡) (lane.restrictScalars 𝓡) hs.fst)
    ((hl.fst.fst.cmap lane).prodMk
      (Disc.pi fun i => Air.disc_via (high.restrictScalars 𝓡) (hs.snd.fst.apply i)))

omit [EmissionCurve.Props] in
theorem Song.disc_addendum {s : 𝓡 → Song} (hs : Disc s) :
    Disc (fun z => Song.addendum (s z)) :=
  let j := hs.snd.snd
  (j.fst.cmap ground).prodMk
    ((j.snd.fst.add (((Disc.const wall.R).mul j.snd.snd).cmap page.dx)).cmap ground)

namespace Song.Good

private abbrev area := nodes overlapTimes

section

omit [EmissionCurve] [EmissionCurve.Props]

private theorem on {x} (hx : x ∈ area) : pull.map x ∈ overlapPatch :=
  ⟨⟨hx.1, trivial⟩, hx.2⟩

private theorem region {x} (hx : x ∈ area) : x ∈ pull.region :=
  ⟨(on hx).1, trivial⟩

private theorem along {f g} (h : page.Base overlapPatch f g) :
    Same area (ground f) (ground g) :=
  fun x hx => (ground_read f x (region hx)).symm.trans
    ((congrArg _ (h _ (on hx))).trans (ground_read g x (region hx)))

private theorem across {f g} (h : page.Layer overlapPatch f g) :
    SameLayer area (lane f) (lane g) :=
  fun x hx b i y hy q hq => (lane_read f x (region hx) b i y hy q hq).symm.trans
    ((congrArg _ (h _ (on hx) b i y hy q hq)).trans (lane_read g x (region hx) b i y hy q hq))

private theorem blank_field {f} (h : page.Base overlapPatch f 0) {x} (hx : x ∈ area) :
    ground f x = 0 := by
  rw [along h _ hx, map_zero]
  rfl

end

variable [Layout] [LayoutBounds] {s : Song} {l} (h : s.Good l)
include h

theorem blank : ∀ t ∈ overlapTimes, s.addendum.Blank t :=
  fun _ ht _ _ => ⟨blank_field h.oldJump ht, blank_field h.oldFlux ht⟩

theorem seam : SameStory (nodes overlapTimes) (s.scroll l).story l.scroll.story := by
  change SameStory _ (tale s.story) (tale l.story)
  apply SameStory.of_all
  · simp only [tale, Story.cell_via]
    exact fun j => across (h.oldStory.cell j)
  · simp only [tale, Story.base_via]
    exact fun j => along (h.oldStory.base j)

end Song.Good

end

/-!
## Recording the vacuum decomposition

Play the angular modes, giving the three vacuum summands at each
physical location. A small technicality: jump solver specialization on
fields uses a wider angular tile, harmless because the specialization
is natural with respect to changing tiles.
-/

namespace Song

private abbrev hear := win.slab.hearSky

variable {t : 𝓡} (ht : t ∈ win.tile.dom)

include ht

omit [EmissionCurve] [EmissionCurve.Props] in
private theorem restore (f : Base) (x a) :
    Packet.restore f ((t, x), a) = win.slab.hear.play f ((t, x), a) :=
  (Packet.restore_apply f (x := ((t, x), a)) ⟨⟨ht, trivial⟩, trivial⟩).trans
    ((win.slab.hear.play_eval f (x := ((t, x), a)) ⟨⟨ht, trivial⟩, trivial⟩ rfl).symm)

variable (x a h : 𝓡) (hh : ‖h‖ < Column.reach)
include hh

private abbrev record (v : Air Sky) := v.via fun f => hear.play f (((t, x), a), h)

omit [EmissionCurve] [EmissionCurve.Props] in
private theorem record_eval (v) : record (t := t) x a h v = v.via (Packet.eval ((t, x), h) a) :=
  congrArg (v.via ·) (funext fun _ => hear.play_eval _ (x := (((t, x), a), h))
    ⟨⟨⟨ht, trivial⟩, trivial⟩, hh⟩ rfl)

private abbrev listen (a : 𝓡) := Pack.sector (E := 𝓒) (Label.angles a 0)

omit [EmissionCurve] [EmissionCurve.Props] in
private theorem record_sector (v) :
    record (t := t) x a h v = (v.via (Packet.ev ((t, x), h))).via (listen a) := by
  change _ = v.via (fun f => listen a (Packet.ev ((t, x), h) f))
  exact congrArg (v.via ·) (funext fun _ => hear.play_sector _ (x := (((t, x), a), h))
    ⟨⟨⟨ht, trivial⟩, trivial⟩, hh⟩)

private theorem current (s : Song) (i) :
    record (t := t) x a h (s.change.shore i) =
      (EmissionCurve.solve i s.addendum).via (TrigonometricField.ev (((t, x), a), h)) :=
  (record_eval ht x a h hh _).trans
    ((EmissionCurve.PktSolver.eval i s.change.edge ht x a h hh).trans
      (EmissionCurve.solve_congr i ht ht (restore ht _) (restore ht _) x a hh))

omit ht hh

theorem play {l} {d} {v : Incident.Profile d} {s : Song} (inc : Incident.GoodP win.slab v)
    (m : s.Mix l (Incident.airP win.slab v)) :
    (s.scroll l).Play s.addendum l.scroll zeta (fun _ => 1) v.φ := by
  intro i t ht x a h hh
  rw [one_smul]
  have ret := zeta_mem ht
  have incEq : record (t := t) x a h (Incident.airP win.slab v) = Incident.sample v.φ t x a h :=
    (record_eval ht x a h hh _).trans (inc.eval ⟨⟨ht, trivial⟩, hh⟩ a)
  change record (t := t) x a h (s.air i) =
      record (t := zeta t) x a h (l.air i) + _ +
      (EmissionCurve.solve i s.addendum).via (TrigonometricField.ev (((t, x), a), h))
  rw [← incEq, ← current ht x a h hh,
    record_sector ht x a h hh, record_sector ret x a h hh,
    record_sector ht x a h hh, record_sector ht x a h hh]
  rw [m i ((t, x), h) ⟨⟨ht, trivial⟩, hh⟩, via_add, via_add]

end Song

/-!
## Physical jump budget from recorded jumps
-/

section

open EmissionCurve.Shoal

abbrev ear := win.slab.hear

namespace Plain

variable {f a} (h : Plain f a)
include h

theorem rounds : Rounds (ear.play f) :=
  ⟨ear.play_zPeriodic rfl rfl rfl h.periodic,
   (ear.play_trig (v := (0, 1)) rfl rfl rfl f).turn (by
     rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one])⟩

theorem jet {t} (ht : t ∈ win.tile.dom) (x y) :
    JetBound (box (ball t) (stretch t) ‖K‖⁻¹) (ear.play f) ((t, x), y) (a (t, x)) := by
  have hx : (t, x) ∈ whole := ⟨ht, trivial⟩
  have p := h.pays hx
  refine ear.playJet (D' := chart.dir (t, x)) ?_ ?_ ?_ ⟨hx, trivial⟩ (p.cjet_any (chart.dir_zero _))
  · rw [chart_dir hx]
    exact fun _ hv => hv.1
  · exact fun _ hv => le_trans hv.2 (show ‖K‖⁻¹ ≤ 1 by trop [])
  · exact fun _ _ => show ‖(0 : 𝓡)‖ ≤ 1 by simp

end Plain

theorem Song.budget [Layout] [LayoutBounds] {s : Song}
    (k : s.change.Sheet) {t} (ht : t ∈ win.tile.dom) :
    EmissionCurve.Shoal.Budget s.addendum (ear.play s.change.d₀) (ear.play s.change.current) 0 t
      (ball t) (stretch t) ‖K‖⁻¹ (‖t‖ ^ (-1.88 : ℝ)) where
  widths :=
    ⟨(norm_zero.trans_le (zero_lt_one.trans (stretch_gt ht)).le),
     (show EmissionCurve.Shoal.base ≤ 1 by trop []).trans (stretch_gt ht).le, (stretch_lt ht).le,
     by trop [], by trop []⟩
  jump := k.1.rounds
  part0 := k.2.1.rounds
  partX := k.F.rounds
  partA := ⟨.zero, .zero⟩
  eqn := by
    change ear.play (_ + Packet.dz _) = _
    rw [map_add, map_zero, add_zero]
    exact congrArg (_ + ·) (ear.play_pd (v := Face.ex) rfl rfl rfl _)
  jet_jump := k.1.jet ht
  jet0 := k.2.1.jet ht
  jetX := k.F.jet ht
  jetA _ _ := (JetBound.const _).mono (norm_zero.trans_le (by positivity))

end

/-! ## Archiving -/

variable [Layout] [LayoutBounds] [PagesTheory] [Theory]

variable [Capacity] [Route] [Skyline] [ChargingGeometry.Selected] [SkylineLaw]
  [Route.Law] [Route.Weight] [Route.Melody]
  [Incident.LongLaw]

private theorem ready {n} (hn : n ∈ noteSet) : Voyage n :=
  let l := launch_good _ hn
  let s := orbit_good _ hn
  let f := Incident.LongLaw.flight (show n.OK from hn).call.request.slow
  ⟨s.sound l (weight_eq hn), s.slim l, Steering.ferries s l,
   Song.play f.toGoodP (mix _ hn), s.blank, s.seam,
   fun _ ht => ⟨_, _, _, Song.budget s.change ht⟩⟩

end

public theorem archiveStep [FiberEquations.PagesTheory] [Memory.Theory] :
    WStep (Route.Law Route.Melody Route.Weight Incident.LongLaw) (: Route.Palimpsest) := by
  filter_upwards with p
  intros
  exact {
    rig_scroll := fun _ d m => Song.disc_scroll (rig_orbit d m) (rig_launch d m)
    rig_addendum := fun _ d m => Song.disc_addendum (rig_orbit d m)
    voyage := fun _ => ready
  }

end HarmonicTransfer.CylinderEvolution

end

end OAI.MathematicalPhysics.NavierStokes
