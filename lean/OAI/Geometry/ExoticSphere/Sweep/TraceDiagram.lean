import OAI.Geometry.ExoticSphere.Sweep.MovingWindows

/-!
Form the local trace with a cup, an insertion, transport around the strip and a cap.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N R : Manifold.Collars.CollaredPiece 2} {I : Type} {K : I → Manifold.Collars.CollaredPiece 2}
  {sites : ∀ i, Skein.WeightedTangle.Site (K i)} {s : Skein.WeightedTangle.Site M}
    {u : Skein.WeightedTangle.Site N}
  {C : Interpretation X} {W : FunctorialAction C}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

structure WindowPair (N R M : Manifold.Collars.CollaredPiece 2) where
  l : Window N M
  r : Window R M
  separated : Separated l.support r.support

namespace WindowPair
variable (A : WindowPair N R M)

def commutesUpTo : WindowPair R N M := ⟨A.r, A.l, A.separated.symm⟩

lemma portless (A : WindowPair N R M) : Portless (vac M) := .vacuum A.l.wide_target

variable (z : ClosedTerm X True (vac N)) (y : ClosedTerm X True (vac R))

def pair : ClosedTerm X True (vac M) :=
  adjoin A.portless (A.l.up z) (A.r.up y)
    (A.separated.mono (A.l.fullSupport_up _) (A.r.fullSupport_up _))

lemma markedWire_pair :
    markedWire (A.pair z y) = markedWire (A.l.up z) + markedWire (A.r.up y) := rfl

lemma fullSupport_pair :
    fullSupport (A.pair z y) = fullSupport (A.l.up z) ⊔ fullSupport (A.r.up y) :=
  by rw [pair,fullSupport_adjoin]

lemma allowedSupport_pair (g : Prop) :
    allowedSupport g (A.pair z y) = allowedSupport g (A.l.up z) ⊔ allowedSupport g (A.r.up y) := by
  unfold allowedSupport pair adjoin
  rw [framedSupport_superpose]
  exact (A.separated.mono (A.l.fullSupport_up _) (A.r.fullSupport_up _)).thinner.footprint_sum _

def left : Context X True (vac N) (vac M) :=
  A.l.port A.portless (A.r.up y) (A.separated.symm.mono (A.r.fullSupport_up _) le_rfl)

def right : Context X True (vac R) (vac M) := A.commutesUpTo.left z

lemma left_e : (A.left y).placements () = A.l.e := rfl

lemma right_e : (A.right z).placements () = A.r.e := rfl

lemma fill_left : (A.left y).fill z = A.pair z y := by
  apply markedWire_ext; rw [left, Window.markedWire_load, WindowPair.markedWire_pair, add_comm]

lemma fill_right : (A.right z).fill y = A.pair z y := by
  rw [right, left, Window.load_adjoin]; rfl

lemma empty_left : (A.left y).fill (empty X True _) = A.r.up y :=
  by rw [left,Window.load_empty]

lemma empty_right : (A.right z).fill (empty X True _) = A.l.up z :=
  A.commutesUpTo.empty_left _

lemma pair_empty : A.pair (empty X True _) (empty X True _) = empty X True _ := by
  rw [← A.fill_left, A.empty_left, A.r.up_empty]

lemma pair_commutesUpTo : A.commutesUpTo.pair y z = A.pair z y :=
  markedWire_ext (by rw [WindowPair.markedWire_pair, WindowPair.markedWire_pair, add_comm]; rfl)

lemma left_step (W : FunctorialAction C) (f : Arrow C (vac N)) :
    W.applyContext (A.left y) f ∈ A.l.step W A.portless f := by
  unfold left; exact A.l.mem_step ..

lemma right_step (W : FunctorialAction C) (f : Arrow C (vac R)) :
    W.applyContext (A.right z) f ∈ A.r.step W A.portless f := A.commutesUpTo.left_step z W f

end WindowPair

abbrev VacuumStripPair (U : Manifold.Collars.OrientedManifold 2) :=
  WindowPair U.cylinder U.cylinder U.cylinder

def pairSlots (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] (a : i ≤ k) (b : j ≤ k)
    (s : i.Before j) :
    VacuumStripPair U :=
  ⟨inside U k i, inside U k j, inside_separated U a b s⟩

lemma Slots.push_pair (c : Sweep.Slots U M) (h : c.ok k)
    (a : i ≤ k) (b : j ≤ k) (s : i.Before j)
    (z y : ClosedTerm X True (vacuumStrip U)) :
    markedWire ((c.window k).up ((pairSlots U a b s).pair z y)) =
      markedWire ((c.window i).up z) + markedWire ((c.window j).up y) := by
  rw [Window.markedWire_up, WindowPair.markedWire_pair, MarkedWire.push_add,
    ← Window.markedWire_up, ← Window.markedWire_up, Window.up_up, Window.up_up]
  change markedWire (((c.window k).pre (inside U k i)).up z) +
      markedWire (((c.window k).pre (inside U k j)).up y) = _
  rw [c.pre_window h a, c.pre_window h b]

namespace OrderedTriple

variable (t : OrderedTriple)

def birth (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] : VacuumStripPair U :=
  pairSlots U t.left_le_first t.middle_le_first t.lm

def death (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] : VacuumStripPair U :=
  pairSlots U t.middle_le_last t.right_le_last t.mr

def before (w : ClosedTerm X True (vacuumStrip U)) :=
  (pairSlots U t.first_le t.rh t.first_r).left w

def after (z : ClosedTerm X True (vacuumStrip U)) :=
  (pairSlots U t.lh t.last_le t.l_last).right z

lemma meet (z y w : ClosedTerm X True (vacuumStrip U)) :
    (t.before w).fill ((t.birth U).pair z y) =
      (t.after z).fill ((t.death U).pair y w) := by
  rw [before, after, WindowPair.fill_left, WindowPair.fill_right]
  apply markedWire_ext
  rw [WindowPair.markedWire_pair, WindowPair.markedWire_pair]

  have p := (base U t.hull).push_pair t.first_le t.left_le_first t.middle_le_first t.lm z y
  have q := (base U t.hull).push_pair t.last_le t.middle_le_last t.right_le_last t.mr y w
  exact (congrArg (· + _) p).trans
    ((add_assoc ..).trans (congrArg (_ + ·) q.symm))

lemma before_empty (z : ClosedTerm X True (vacuumStrip U)) :
    (t.before z).fill (empty X True _) = (inside U t.hull t.r).up z :=
  (pairSlots U t.first_le t.rh t.first_r).empty_left z

lemma after_empty (z : ClosedTerm X True (vacuumStrip U)) :
    (t.after z).fill (empty X True _) = (inside U t.hull t.l).up z :=
  (pairSlots U t.lh t.last_le t.l_last).empty_right z

lemma lr_hull : t.r ⊔ t.l = t.hull := sup_comm ..

def directPath (g : Prop) (z : ClosedTerm X True (vacuumStrip U)) :=
  movingWindowPath (base U t.hull) g (le_of_eq t.lr_hull) z

lemma directPath_lo (g : Prop) (z : ClosedTerm X True (vacuumStrip U)) :
    (t.directPath g z).lo = (inside U t.hull t.r).up z :=
  movingWindowPath_lo ..

lemma directPath_hi (g : Prop) (z : ClosedTerm X True (vacuumStrip U)) :
    (t.directPath g z).hi = (inside U t.hull t.l).up z :=
  movingWindowPath_hi ..

def zigzag (W : FunctorialAction C)
    (z w : ClosedTerm X True (vacuumStrip U)) (e f : Arrow C (vacuumStrip U)) :
      Arrow C (vacuumStrip U) :=
  W.applyContext (t.after z) f * W.applyContext (t.before w) e

variable (W : FunctorialAction C) {z w y : ClosedTerm X True (vacuumStrip U)}
  {e f : Arrow C (vacuumStrip U)}

lemma zigzag_join (h : e.tgt = (t.birth U).pair z y)
    (k : f.src = (t.death U).pair y w) :
    (W.applyContext (t.after z) f).src = (W.applyContext (t.before w) e).tgt := by
  rw [ContextAction.src_applyContext, ContextAction.tgt_applyContext, h, k, t.meet]

lemma zigzag_route (z w : ClosedTerm X True (vacuumStrip U)) (h : e.src = empty X True _)
    (k : f.tgt = empty X True _) :
    (t.zigzag W z w e f).Route ((inside U t.hull t.r).up w) ((inside U t.hull t.l).up z) := by
  constructor
  · rw [zigzag, Arrow.src_mul, ContextAction.src_applyContext, h, before_empty]
  · rw [zigzag, Arrow.tgt_mul, ContextAction.tgt_applyContext, k, after_empty]

end OrderedTriple

structure DualPair (C : Interpretation X) (t : OrderedTriple)
    (z : ClosedTerm X True (vacuumStrip U)) where
  spectator : ClosedTerm X True (vacuumStrip U)
  eta : Arrow C (vacuumStrip U)
  eps : Arrow C (vacuumStrip U)
  birth : eta.Route (empty X True _) ((t.birth U).pair z spectator)
  death : eps.Route ((t.death U).pair spectator z) (empty X True _)
  degree : Degree
  homDegree_zero : degree.1 = 0
  grade_eta : eta.grade degree
  grade_eps : eps.grade (-degree)

namespace DualPair

variable {z : ClosedTerm X True (vacuumStrip U)}
  (A : DualPair C t z)

lemma join (W : FunctorialAction C) :
    (W.applyContext (t.after z) A.eps).src = (W.applyContext (t.before z) A.eta).tgt :=
  t.zigzag_join W A.birth.2 A.death.1

def snake (W : FunctorialAction C) : Arrow C (vacuumStrip U) :=
  t.zigzag W z z A.eta A.eps

lemma snake_route (W : FunctorialAction C) :
    (A.snake W).Route ((inside U t.hull t.r).up z) ((inside U t.hull t.l).up z) :=
  t.zigzag_route W z z A.birth.1 A.death.2

lemma snake_grade (W : FunctorialAction C) : (A.snake W).grade 0 := by
  rw [← neg_add_cancel A.degree]
  exact Arrow.grade_mul (W.grade_applyContext _ A.grade_eps) (W.grade_applyContext _ A.grade_eta)

/-- The snake holds up to scalar. -/
def ScaledSnake (D : Transport W g) (r : ℂ) :=
  A.snake W = r • D.transportId (t.directPath g z)

def SnakeIdentity (D : Transport W g) :=
  A.snake W = D.transportId (t.directPath g z)

lemma scaledSnake_one (D : Transport W g) :
    A.ScaledSnake D 1 ↔ A.SnakeIdentity D := by rw [ScaledSnake,SnakeIdentity,Arrow.one_action]

end DualPair

structure BackgroundSlot (c : Sweep.Slots U M) (b : ClosedTerm X True s) (i : Interval) : Prop where
  portless : Portless s
  ok : c.ok i
  separated : Separated (fullSupport b) (c.window i).support

namespace BackgroundSlot
variable {c : Sweep.Slots U M} {b : ClosedTerm X True s}

lemma mono (p : BackgroundSlot c b i) (e : j ≤ i) : BackgroundSlot c b j :=
  ⟨p.portless, c.mono p.ok e, p.separated.mono le_rfl (c.support_mono p.ok e)⟩

abbrev slot (p : BackgroundSlot c b i) := (c.window i).port p.portless b p.separated

def add (p : BackgroundSlot c b i) (z : ClosedTerm X True (vacuumStrip U)) :=
  p.slot.fill z

lemma markedWire_add (p : BackgroundSlot c b i) (z : ClosedTerm X True (vacuumStrip U)) :
    markedWire (p.add z) = markedWire b + markedWire ((c.window i).up z) :=
  (c.window i).markedWire_load p.portless b p.separated z

lemma add_empty (p : BackgroundSlot c b i) :
    p.add (empty X True _) = b :=
  (c.window i).load_empty p.portless b p.separated

lemma separated_add (p : BackgroundSlot c b i) {V} (h : Separated (fullSupport b) V)
    (s : Separated (c.window i).support V) (z : ClosedTerm X True (vacuumStrip U)) :
    Separated (fullSupport (p.add z)) V :=
  (c.window i).load_separated p.portless b p.separated h s z

variable (p : BackgroundSlot c b t.hull)
    (y : ClosedTerm X True (vacuumStrip U))

def nestedDuals := (p.mono t.mh).add y

lemma markedWire_nestedDuals :
    markedWire (p.nestedDuals y) = markedWire b + markedWire ((c.window t.m).up y) :=
  (p.mono t.mh).markedWire_add y

lemma left : BackgroundSlot c (p.nestedDuals y) t.l :=
  ⟨p.portless, c.mono p.ok t.lh,
    (p.mono t.mh).separated_add (p.mono t.lh).separated
      (c.separated p.ok t.lh t.mh t.lm).symm y⟩

lemma right : BackgroundSlot c (p.nestedDuals y) t.r :=
  ⟨p.portless, c.mono p.ok t.rh,
    (p.mono t.mh).separated_add (p.mono t.rh).separated
      (c.separated p.ok t.mh t.rh t.mr) y⟩

lemma birth (z : ClosedTerm X True (vacuumStrip U)) :
    (p.mono t.first_le).add ((t.birth U).pair z y) =
      (p.left y).add z := by
  apply markedWire_ext
  rw [markedWire_add, markedWire_add, markedWire_nestedDuals, OrderedTriple.birth,
      c.push_pair (c.mono p.ok t.first_le)]
  abel

lemma death (z : ClosedTerm X True (vacuumStrip U)) :
    (p.mono t.last_le).add ((t.death U).pair y z) =
      (p.right y).add z := by
  apply markedWire_ext
  rw [markedWire_add, markedWire_add, markedWire_nestedDuals, OrderedTriple.death,
      c.push_pair (c.mono p.ok t.last_le)]
  abel

end BackgroundSlot

namespace DualPair

variable {z : ClosedTerm X True (vacuumStrip U)}
  (A : DualPair C t z) (W : FunctorialAction C)
  {c : Sweep.Slots U M} {b : ClosedTerm X True s}
  (p : BackgroundSlot c b t.hull)

def enter : Arrow C s := W.applyContext (p.mono t.first_le).slot A.eta

def exit : Arrow C s := W.applyContext (p.mono t.last_le).slot A.eps

lemma enter_route : (A.enter W p).Route b ((p.left A.spectator).add z) := by
  have h := A.birth.applyContext W.toContextAction (p.mono t.first_le).slot
  exact ⟨h.1.trans (p.mono t.first_le).add_empty, h.2.trans (p.birth ..)⟩

lemma exit_route : (A.exit W p).Route ((p.right A.spectator).add z) b := by
  have h := A.death.applyContext W.toContextAction (p.mono t.last_le).slot
  exact ⟨h.1.trans (p.death ..), h.2.trans (p.mono t.last_le).add_empty⟩

lemma enter_grade : (A.enter W p).grade A.degree := W.grade_applyContext _ A.grade_eta

lemma exit_grade : (A.exit W p).grade (-A.degree) := W.grade_applyContext _ A.grade_eps

lemma enter_mem : A.enter W p ∈ (c.window t.first).step W p.portless A.eta :=
  (c.window t.first).mem_step W p.portless A.eta b (p.mono t.first_le).separated

lemma exit_mem : A.exit W p ∈ (c.window t.last).step W p.portless A.eps :=
  (c.window t.last).mem_step W p.portless A.eps b (p.mono t.last_le).separated

end DualPair

structure SweepRegion (X : Labels) (U : Manifold.Collars.OrientedManifold 2)
    (s : Skein.WeightedTangle.Site M) where
  annularChart : AnnularChart U M
  portless : Portless s
  background : ClosedTerm X True s
  regionSupport : SupportPair M.inside.X
  separated : Separated (fullSupport background) regionSupport

abbrev SweepRegion.slots (B : SweepRegion X U s) := B.annularChart.slots

abbrev SweepRegion.admissibleInterval (B : SweepRegion X U s) :=
  AdmissibleInterval B.slots B.regionSupport

lemma SweepRegion.backgroundSlot (B : SweepRegion X U s) (h : B.admissibleInterval i) :
    BackgroundSlot B.slots B.background i :=
  ⟨B.portless, h.ok, B.separated.mono le_rfl h.support⟩

abbrev SweepRegion.stationarySpectator (B : SweepRegion X U s) (h : B.admissibleInterval t.hull)
    (y : ClosedTerm X True (vacuumStrip U)) := (B.backgroundSlot h).nestedDuals y

lemma OrderedTriple.long (t : OrderedTriple) (s : t.hull.Short) :
    (t.l ⊔ t.r.dn).Pair t.m :=
  (t.lm.pair s t.lh t.mh).supL (t.mr.pair s t.mh t.rh).dn

lemma OrderedTriple.long_short (t : OrderedTriple) (s : t.hull.Short) :
    (t.l ⊔ t.r.dn).Short :=
  (t.long s).short.mono le_sup_left

lemma AdmissibleInterval.long {c : AnnularChart U M} {V}
    (h : AdmissibleInterval c.slots V t.hull) :
    Leg c.slots V t.l t.r.dn :=
  ⟨h.mono t.lh, (h.mono t.rh).dn, t.long_short h.short⟩

namespace SweepRegion

variable (B : SweepRegion X U s) (h : B.admissibleInterval t.hull)
    (y : ClosedTerm X True (vacuumStrip U))

lemma long_separated :
    Separated (fullSupport (B.stationarySpectator h y)) (totalSupportSupport B.slots B.regionSupport
        t.l t.r.dn) :=
  ((B.backgroundSlot h).mono t.mh).separated_add (B.separated.mono le_rfl inf_le_left)
    ((B.annularChart.separated (t.long h.short)).symm.mono le_rfl inf_le_right) y

variable {z : ClosedTerm X True (vacuumStrip U)}
    (hz : AdmissibleSweepTerm B.slots B.regionSupport g z)

def sweepPath : ClosedPath X g (fun _ : Topology.Prism.interval => s) 0 1 :=
  h.long.path B.portless hz (B.stationarySpectator h y) (B.long_separated h y)

lemma sweepPath_markedWire (r) :
    markedWire ((B.sweepPath h y hz).atP r) =
      markedWire B.background + markedWire ((B.slots.window t.m).up y) +
        (markedWire z).push (B.slots.window (t.l.move t.r.dn r)).e := by
  rw [sweepPath, Leg.path_markedWire, stationarySpectator, BackgroundSlot.markedWire_nestedDuals]

lemma sweepPath_lo :
    (B.sweepPath h y hz).lo = ((B.backgroundSlot h).left y).add z :=
  Leg.path_lo ..

lemma sweepPath_hi :
    (B.sweepPath h y hz).hi = ((B.backgroundSlot h).right y).add z := by
  apply markedWire_ext
  rw [markedWire_hi, sweepPath_markedWire, Interval.move_one]
  rw [BackgroundSlot.markedWire_add, BackgroundSlot.markedWire_nestedDuals,
      Window.markedWire_up (B.slots.window t.r)]
  rw [show B.slots.window t.r.dn = B.slots.window t.r from B.annularChart.window_dn _]

end SweepRegion

namespace DualPair

variable {z : ClosedTerm X True (vacuumStrip U)} (A : DualPair C t z)
  (D : Transport W g)
  (B : SweepRegion X U s) (h : B.admissibleInterval t.hull)
  (hz : AdmissibleSweepTerm B.slots B.regionSupport g z)

def sweepArrow : Arrow C s := D.transportId (B.sweepPath h A.spectator hz)

lemma sweepArrow_route :
    (A.sweepArrow D B h hz).Route
      (((B.backgroundSlot h).left A.spectator).add z) (((B.backgroundSlot h).right A.spectator).add
          z) :=
  ⟨B.sweepPath_lo .., B.sweepPath_hi ..⟩

lemma sweepArrow_grade : (A.sweepArrow D B h hz).grade 0 := D.grade_transportId _

lemma sweepArrow_mem :
    A.sweepArrow D B h hz ∈ transportStep D B.portless (movingWindowPath B.slots g h.long.span z) :=
  h.long.pass_mem D B.portless hz _ (B.long_separated h A.spectator)

def traceStroke : Arrow C s :=
  A.exit W (B.backgroundSlot h) * A.sweepArrow D B h hz * A.enter W (B.backgroundSlot h)

lemma traceStroke_route : (A.traceStroke D B h hz).Route B.background B.background :=
  ((A.exit_route W (B.backgroundSlot h)).mul (A.sweepArrow_route D B h hz)).mul
    (A.enter_route W (B.backgroundSlot h))

lemma traceStroke_grade : (A.traceStroke D B h hz).grade 0 := by
  rw [show (0 : Degree) = -A.degree + 0 + A.degree by abel]
  exact Arrow.grade_mul (Arrow.grade_mul (A.exit_grade ..) (A.sweepArrow_grade ..))
    (A.enter_grade ..)

variable {F G H : Step C s}

lemma traceStroke_chain
    (a : A.enter W (B.backgroundSlot h) ∈ F)
    (b : A.sweepArrow D B h hz ∈ G)
    (c : A.exit W (B.backgroundSlot h) ∈ H) :
    A.traceStroke D B h hz ∈ H * G * F :=
  have j := A.exit_route W (B.backgroundSlot h)
  have k := A.sweepArrow_route D B h hz
  Step.mul_mem (Step.mul_mem c b (j.join k)) a
    ((j.mul k).join (A.enter_route W (B.backgroundSlot h)))

lemma traceStroke_mem :
    A.traceStroke D B h hz ∈
      (B.slots.window t.last).step W B.portless A.eps *
      transportStep D B.portless (movingWindowPath B.slots g h.long.span z) *
      (B.slots.window t.first).step W B.portless A.eta :=
  A.traceStroke_chain D B h hz
    (A.enter_mem W (B.backgroundSlot h)) (A.sweepArrow_mem ..) (A.exit_mem W (B.backgroundSlot h))

end DualPair

def HasDuals (D : Transport W g) (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] : Prop :=
  ∀ (t : OrderedTriple) (z : ClosedTerm X True (vacuumStrip U)), ∃ A : DualPair C t z,
    A.SnakeIdentity D

end Sweep

end

end OAI.Geometry.ExoticSphere
