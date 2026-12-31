module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Solver
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Grammy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Training
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Big
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.StereoBeacon
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Motion
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Poster
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arrival
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Admit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Office
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pins
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass.Hot.Swing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Till

/-!
# Booking and sale in a regular county

Put the regular appointment in business.

1. Any holder of a regular room has a seat. Backing at actual widths
   is physical, via the port in an eligible county.
2. **Widely pay both missions**. The advertised near is literally
   the booking; reach also an appointment off site. Only the scale
   has to agree there. The regular government is calibrated with
   velocities measured on that remote: these happen to be the required
   velocities, by matching hubs and limits.
3. Thus any two bookings exchange at any common height. Self-exchange
   suffices for sale.
4. For sampling motion, repeat literally over rows; apply the grammy at
   the high threshold using the posters there; this gives resonance
   for the low draws along the sample.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Gig
open _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  (W : Hanger g)
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {W} [Vacuum.VacuumKit] {L : Daylight g.setup}
variable [g.ValidBig]
variable (T : Training W L)

namespace Training

include T

open Latitude Clearance Rush Cabaret

section

variable (c : County g W.T.K I) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
variable (d : Deck U) (m : (W.Rgov.script.theme I).Records)
variable (s : Sign) (j : ℚ)

variable (fc : Col → g.clock.Color)
variable (p : Pass g W.T.K I)
variable (hq : p.v.d.p ∉ g.S₀) (t : AlleyTerrain (W.scope p.v.d hq))

variable {c x d m s j fc p hq t}
variable (R : RRoom W c x d m s j) (h : p.Books W.toPallas hq U x t L c s fc)

section
include R

omit [g.ValidBig] in
public theorem rseated : (W.rSeat c x d m).Seated where
  keyed := T.rkey
  under := R.under
  ok := R.ok
  fueled := W.rFuel U c x
  age := (T.exec.grow.regular R.eligible R.under).lights R.ok
  fluid := (T.exec.grow.regular R.eligible R.under).fluid R.ok

include h

omit [g.ValidBig] in
lemma rbacks :
    (W.rSeat c x d m).Backs (p.book W.toPallas hq U x t).office where
  seated := T.rseated R
  opens := Signal.visit_opens ..
  encore := by
    obtain ⟨port, tends, arrival⟩ := h.arrival T.ready
    intro K Z e w far
    have far' := far.pre (.id U)
    exact
     { fitting := (h.fitting T.ready).reindex ⟨e.base, e.tendsto⟩
       wide := far.lim
       done := T.exec.seal.visit p.v.d hq (far'.post (stageStep Z))
       finale := (T.exec.sunny.rOvation _ hq).finale (arrival.board e) tends far' }

lemma rwindow :
    Window L (W.rSeat c x d m)
      (p.book W.toPallas hq U x t) s fc j :=
  have calm := h.calm T.ready T.sheen d
  ⟨calm, T.rbacks R h,
    Booking.patron W.toAgora calm R.covers R.pos⟩

lemma poster {l z} {α}
    (v : (W.rSeat c x d m).Voucher
      (p.book W.toPallas hq U x t).toMood s fc j l z α) :
    (W.rSeat c x d m).Poster L (g.clock.vol p.d)
      (p.v.hover x (W.scope _ hq)).base
      (fun _ _ => (W.visitEmb _ hq).spec)
      ((p.book W.toPallas hq U x t).tune s fc) j (rate g.clock s fc j)
      (s.band j z).Wide (Choreo.ink ((W.rSeat c x d m).career s.pair.face) α) :=
  have w := T.rwindow R h
  ⟨t, (p.book W.toPallas hq U x t).run, w.backs, w.patron, v.resonates⟩

end

/-! ### Advertising and exchange at any sufficient height -/

abbrev rCard (_ : p.Books W.toPallas hq U x t L c s fc) : CardR W.tree I where
  v := p.v
  h := hq
  root := (p.book W.toPallas hq U x t).n.ref
  speed := (p.book W.toPallas hq U x t).w s fc

section

omit [VelocityKit] [Reamp] T [Vacuum.VacuumKit] [g.ValidBig]

include h

lemma run_eq :
    ((rCard (W := W) h).near (s.pins j) x).run =
      (p.book W.toPallas hq U x t).run := by
  let v := rCard (W := W) h
  calc
    _ = (v.hover x).near (W.tree.turn v.index) := rfl
    _ = radio (fun _ => W.tree.turn v.index) (v.hover x).base := rfl
    _ = radio (fun _ => W.visitEmb p.v.d hq) (p.v.hover x _).base := rfl
    _ = _ := rfl

lemma meeting_eq :
    ((rCard (W := W) h).near (s.pins j) x).meeting =
      (p.book W.toPallas hq U x t).meeting s fc j :=
  congrArg (((rCard (W := W) h).near (s.pins j) x).meeting.next)
    (run_eq (W := W) (j := j) h)

end

include R h

lemma startsR (N : W.FarFleet) {l} (le : p.hi ≤ l) :
    StartsR L N (s.pins j) x d.epoch
      ((W.rSeat c x d m).career s.pair.face) (s.band j l).Wide
      (rCard (W := W) h)
      ((p.book W.toPallas hq U x t).bill s fc j) := by
  have w := T.rwindow R h
  obtain ⟨u, k⟩ := h.hot.reach_calm T.sheen hq N
  exact
    { swing := h.hot.swing
      velocity := measured_velocity (velocity j (k d)) rfl
      far := w.funded_match T.agency (k d) rfl le
      near := by
        let q := (rCard (W := W) h).near (s.pins j) x
        change Stereo.Career.Funded _ (q.meeting.next q.run) _ _ _ _ _
        rw [run_eq (W := W) (j := j) h]
        exact w.funded T.agency le }

lemma rexchange
    {p' : Pass g W.T.K I} {hq' t'}
    (h' : p'.Books W.toPallas hq' U x t' L c s fc) :
    Exchange (W.rSeat c x d m)
      (p.book W.toPallas hq U x t).toMood
      (p'.book W.toPallas hq' U x t').toMood s fc j := by
  intro l le le'
  have w := T.rwindow R h
  obtain ⟨N, prepared⟩ := T.ready.fleet
  rw [← meeting_eq (W := W) (j := j) h, ← meeting_eq (W := W) (j := j) h']
  exact T.gov.regular N prepared
    w.calm.sky.sub (pin_x j w.calm) (pin_y j w.calm) (w.runs T.shoulder)
    (T.startsR R h N le) (T.startsR R h' N le') (h.hot.duet h'.hot)

end

/-! ### Use the window -/

public theorem rvenue : ShowR W L := by
  intro I U c x d m s j fc p hq t R h
  exact T.sell ((T.rwindow R h).kiosk (T.rexchange R h h))

public theorem rtransfer : PairR W L := by
  intro I U c x d m s j fc p hq t p' hq' t' R h h'
    _ _ _ _ v
  exact Exchange.transfer (T.rexchange R h h') R.pos v

open Cuisine Tide

public theorem repeatR [Coast] [Solver] (gram : Grammy W.toPalace L) :
    RepeatR W L := by
  intro I U c x d m s j fc p hq t K Z I' U' π l z α le R h v c' d' β row
  apply v.toDraw.sample
  · exact row.mono fun k ⟨_, _, _, _, v'⟩ => v'.ready
  · exact row.mono fun k ⟨_, _, _, _, v'⟩ => v'.active
  · refine gram.sample π _ ?_ (T.poster R h v) ?_
    · exact s.covers R.pos le
    refine row.mono ?_
    rintro k ⟨sync, R', t', h', v'⟩
    let P := W.rSeat (c' k) (x.reindex (π.piece k)) (d' k) (m.pull (π.piece k))
    refine ⟨_, P.f, P.A, P.sched, sync, ?_⟩
    rw [← p.reindex_base]
    exact T.poster R' h' v'

end Training

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
