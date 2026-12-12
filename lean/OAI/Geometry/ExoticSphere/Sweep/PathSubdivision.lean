import OAI.Geometry.ExoticSphere.Sweep.TraceDiagram

/-!
Subdivide the motion of a wire into paths supported in individual windows and stagger two such paths
to keep their supports separated.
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

abbrev changeSeparation (g : Prop) (x : Term X True sites s) : Term X g sites s :=
  x.changeConstraint fun _ => x.disjointWeights

lemma transportable_of_motion (d : Portless s) (b : ClosedTerm X True s)
    {x : P → ClosedTerm X g (vac M)} (h : TermPlot x)
    (sep : Separated (fullSupport b) (Sweep.area x)) :
    ∃ y : P → ClosedTerm X g s, TermPlot y ∧
      ∀ p, markedWire (y p) = markedWire b + markedWire (x p) :=
  ⟨_, superpose_smoothFamily (fun _ => d) (TermPlot.const (changeSeparation g b)) h
    (sep.mono ((area_const (changeSeparation g b)).trans RawSupport.footprint_fullSupport)
        le_rfl).total,
    fun _ => rfl⟩

variable {c : Sweep.Slots U M} {V : SupportPair M.inside.X}
    {z : ClosedTerm X True (vacuumStrip U)}

lemma slotMotion (d : Portless s) (k : c.ok i)
    {x : P → ClosedTerm X g (vacuumStrip U)} (pp : TermPlot x) (a : safe c V (Sweep.area x))
    {j : P → Interval} (h : SmoothIntervals j) (e : ∀ p, j p ≤ i)
    (b : ClosedTerm X True s) (sep : Separated (fullSupport b) (V ⊓ (c.window i).support)) :
    ∃ y : P → ClosedTerm X g s, TermPlot y ∧
      ∀ p, markedWire (y p) = markedWire b + (markedWire (x p)).push (c.window (j p)).e := by
  obtain ⟨_, p, w⟩ := transportable_of_motion d b ((h.window c k e).up pp)
    (sep.mono le_rfl (area_slots a k h e))
  exact ⟨_, p, fun q => by rw [w, Window.markedWire_up]⟩

abbrev ParameterSquare := Topology.Prism.interval.prod Topology.Prism.interval

abbrev MotionPath (X : Labels) (g : Prop) (s : Skein.WeightedTangle.Site M) :=
  ClosedPath X g (fun _ : Topology.Prism.interval => s) 0 1

/-- Triangle criterion. Left edge assumed constant, top edge = bottom then right. -/
lemma triangle (D : Transport W g) (bottom right top : MotionPath X g s)
    {f : ParameterSquare → ClosedTerm X g s} (pp : TermPlot f)
    (b : ∀ p, markedWire (f (Topology.Prism.pair p 0)) = markedWire (bottom.atP p))
    (r : ∀ q, markedWire (f (Topology.Prism.pair 1 q)) = markedWire (right.atP q))
    (t : ∀ p, markedWire (f (Topology.Prism.pair p 1)) = markedWire (top.atP p))
    (l : ∀ q, markedWire (f (Topology.Prism.pair 0 q)) = markedWire (f (Topology.Prism.pair 0 1))) :
    D.transportId top = D.transportId right * D.transportId bottom := by
  have e := (D.parallel_square bottom top (TermPath.const 0 1 top.lo) right pp
    (fun p => markedWire_ext (b p)) (fun p => markedWire_ext (t p))
    (fun q => markedWire_ext ((l q).trans (t 0)))
    (fun q => markedWire_ext (r q))).balance
  rwa [D.transportId_const, (D.route_transportId top).before] at e

namespace Interval

/-- Bilinear triangle of positions. -/
def tri (i j k : Interval) (p : ParameterSquare) :=
  i.move (j.move k (Topology.Prism.right p)) (Topology.Prism.left p)

lemma tri_bottom (i j k : Interval) (p : Topology.Prism.interval) :
    i.tri j k (Topology.Prism.pair p 0) = i.move j p := by
  change i.move (j.move k 0) p = _
  rw [move_zero]

lemma tri_top (i j k : Interval) (p : Topology.Prism.interval) :
    i.tri j k (Topology.Prism.pair p 1) = i.move k p := by
  change i.move (j.move k 1) p = _
  rw [move_one]

lemma tri_left (i j k : Interval) (p : Topology.Prism.interval) :
    i.tri j k (Topology.Prism.pair 0 p) = i := move_zero ..

lemma tri_right (i j k : Interval) (p : Topology.Prism.interval) :
    i.tri j k (Topology.Prism.pair 1 p) = j.move k p := move_one ..

lemma tri_le {l} (a : i ≤ l) (b : j ≤ l) (c : k ≤ l) (p) :
    i.tri j k p ≤ l :=
  move_le a (move_le b c _) _

lemma Before.tri {r s t : Interval} (a : i.Before r) (b : j.Before s) (c : k.Before t) (p) :
    (i.tri j k p).Before (r.tri s t p) :=
  a.move (b.move c _) _

end Interval

lemma SmoothIntervals.tri (i j k : Interval) :
    SmoothIntervals (i.tri j k) :=
  (const i).move ((edge j k).pull (Topology.Prism.snd _ _)) (Topology.Prism.fst _ _)

namespace Leg

variable (L : Leg c V i j) (D : Transport W g) (d : Portless s)
    (hz : AdmissibleSweepTerm c V g z)

lemma split (m : AdmissibleInterval c V k) (e : k ≤ i ⊔ j)
    (b : ClosedTerm X True s) (h : Separated (fullSupport b) (totalSupportSupport c V i j)) :
    L.pass D d hz b h =
      (L.split_r m e).pass D d hz b (h.mono le_rfl (L.support_mono e le_sup_right)) *
      (L.split_l m e).pass D d hz b (h.mono le_rfl (L.support_mono le_sup_left e)) := by
  obtain ⟨_, p, w⟩ := slotMotion d L.span (TermPlot.const (changeSeparation g z))
    (hz.safe.mono (area_const _)) (SmoothIntervals.tri i k j)
    (Interval.tri_le le_sup_left e le_sup_right) b h
  refine triangle D _ _ _ p ?_ ?_ ?_ ?_
  · intro; rw [w, path_markedWire, Interval.tri_bottom]; rfl
  · intro; rw [w, path_markedWire, Interval.tri_right]; rfl
  · intro; rw [w, path_markedWire, Interval.tri_top]; rfl
  · intro; rw [w, w, Interval.tri_left, Interval.tri_left]

def walk : Step C s where
  strokes := {v | ∃ b h, L.pass D d hz b h = v}
  deterministic := by
    rintro _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩
    exact Step.unique _ (L.pass_mem ..) (L.pass_mem ..)

lemma walk_mem (b h) :
    L.pass D d hz b h ∈ L.walk D d hz := ⟨_, _, rfl⟩

lemma walk_le :
    L.walk D d hz ≤ transportStep D d (movingWindowPath c g L.span z) := by
  rintro _ ⟨_, _, rfl⟩
  exact L.pass_mem ..

lemma walk_split (m : AdmissibleInterval c V k) (e : k ≤ i ⊔ j) :
    L.walk D d hz ≤ (L.split_r m e).walk D d hz * (L.split_l m e).walk D d hz := by
  apply Step.le
  rintro _ ⟨b, h, rfl⟩
  rw [L.split D d hz m e]
  exact Step.mul_mem (walk_mem ..) (walk_mem ..) ((route ..).join (route ..))

lemma walk_short (m : AdmissibleInterval c V k) (e : i ⊔ j = k) :
    L.walk D d hz ≤
      (c.window k).step W d (D.transportId (movingWindowPath (base U k) g e.le z)) := by
  apply Step.le
  rintro _ ⟨b, h, rfl⟩
  rw [L.pass_short D d hz b h m e.le (h.mono le_rfl (L.into m e.ge))]
  exact Window.mem_step ..

end Leg

lemma Leg.pass_shift {c : AnnularChart U M} (L : Leg c.slots V i j)
    (D : Transport W g) (d : Portless s) (hz : AdmissibleSweepTerm c.slots V g z)
    (n : ℤ) (b h h') :
    (L.shift n).pass D d hz b h' = L.pass D d hz b h := by
  refine congrArg D.transportId (TermPath.ext (funext fun p => markedWire_ext ?_))
  rw [path_markedWire, path_markedWire, ← Interval.mul_move, c.window_shift]

lemma Leg.walk_shift {c : AnnularChart U M} (L : Leg c.slots V i j)
    (D : Transport W g) (d : Portless s) (hz : AdmissibleSweepTerm c.slots V g z)
    (n : ℤ) :
    (L.shift n).walk D d hz = L.walk D d hz := by
  apply le_antisymm
  · rintro _ ⟨b, h, rfl⟩
    have k := h
    rw [totalSupport_shift] at k
    exact ⟨_, k, (L.pass_shift D d hz n b k h).symm⟩
  · rintro _ ⟨b, h, rfl⟩
    exact ⟨b, by rwa [totalSupport_shift], L.pass_shift ..⟩

lemma Window.port_cancel (A : Window N M) (d : Portless s)
    {a b : ClosedTerm X True s} {h : Separated (fullSupport a) A.support}
      {k : Separated (fullSupport b) A.support}
    {z : ClosedTerm X True (vac N)}
    (e : (A.port d a h).fill z = (A.port d b k).fill z) :
    a = b := by
  have p := congrArg markedWire e
  rw [markedWire_load, markedWire_load] at p
  exact cancel d p (h.mono le_rfl (A.fullSupport_up _)) (k.mono le_rfl (A.fullSupport_up _))

variable {y : ClosedTerm X True (vacuumStrip U)}

/-- An arrow can be carried along any leg. -/
structure Transportable (D : Transport W g) (d : Portless s)
    (hz : AdmissibleSweepTerm c V g z) (hy : AdmissibleSweepTerm c V g y)
    (f : Arrow C (vacuumStrip U)) : Prop where
  route : f.Route z y
  across {i j : Interval} (L : Leg c V i j) (b h) :
    L.pass D d hy b h * W.applyContext (L.left d b h) f =
      W.applyContext (L.right d b h) f * L.pass D d hz b h

lemma Transportable.walk {D : Transport W g} {d : Portless s} {hz : AdmissibleSweepTerm c V g z}
    {hy : AdmissibleSweepTerm c V g y} {f : Arrow C (vacuumStrip U)}
    (p : Transportable D d hz hy f)
    (L : Leg c V i j) :
    L.walk D d hy * (c.window i).step W d f =
      (c.window j).step W d f * L.walk D d hz := by
  apply le_antisymm
  · apply Step.le
    rintro _ ⟨_, ⟨a, h, rfl⟩, _, m, e, rfl⟩
    obtain ⟨b, k, rfl⟩ := (Window.mem_iff ..).mp m
    rw [(L.route ..).1, ContextAction.tgt_applyContext, p.route.2] at e
    cases (c.window i).port_cancel d e
    erw [p.across L a h]
    exact Step.mul_mem (Window.mem_step ..) (L.walk_mem ..)
      ((p.route.applyContext ..).join (L.route ..))
  · apply Step.le
    rintro _ ⟨_, m, _, ⟨a, h, rfl⟩, e, rfl⟩
    obtain ⟨b, k, rfl⟩ := (Window.mem_iff ..).mp m
    rw [ContextAction.src_applyContext, (L.route ..).2, p.route.1] at e
    cases (c.window j).port_cancel d e.symm
    erw [← p.across L a h]
    exact Step.mul_mem (L.walk_mem ..) (Window.mem_step ..)
      ((L.route ..).join (p.route.applyContext ..))

lemma transportable_point (D : Transport W g) (d : Portless s)
    (hz : AdmissibleSweepTerm c V g z) :
    Transportable D d hz hz (C.idArrow z) where
  route := C.route_idArrow z
  across L b h := by
    rw [W.applyContext_idArrow, W.applyContext_idArrow, (L.route ..).before, (L.route ..).after]

namespace Leg

variable (L : Leg c V i j) (d : Portless s)
    {z : Context X True u (vacuumStrip U)}
    (hz : AdmissibleSweepTerm c V g z)
    (b : ClosedTerm X True s) (h : Separated (fullSupport b) (totalSupportSupport c V i j))

def motion : MovingContext X g (fun _ : Topology.Prism.interval => u) (fun _ => s) 0 1 :=
  under d b (movingWindowPath c g L.span z) (h.mono le_rfl (L.zone_le hz))

lemma motion_markedWire (p) :
    markedWire ((L.motion d hz b h).atP p) =
      markedWire b + (markedWire z).push (c.window (i.move j p)).e := by
  rw [motion, markedWire_under, movingWindowPath_markedWire]

lemma motion_e (p) :
    ((L.motion d hz b h).atP p).placements () =
      (z.placements ()).comp (c.window (i.move j p)).e :=
  (c.window (i.move j p)).up_e (changeSeparation g z) ()

lemma motion_lo :
    (L.motion d hz b h).lo = (L.left d b h).pre z := by
  apply term_ext
  · rw [markedWire_lo, motion_markedWire, Interval.move_zero, markedWire_pre, left,
        Window.markedWire_port, Window.port_e]
  · funext a; cases a; rw [Context.pre_e, left, Window.port_e]
    exact (L.motion_e d hz b h 0).trans (by rw [Interval.move_zero])

lemma motion_hi :
    (L.motion d hz b h).hi = (L.right d b h).pre z := by
  apply term_ext
  · rw [markedWire_hi, motion_markedWire, Interval.move_one, markedWire_pre, right,
        Window.markedWire_port, Window.port_e]
  · funext a; cases a; rw [Context.pre_e, right, Window.port_e]
    exact (L.motion_e d hz b h 1).trans (by rw [Interval.move_one])

lemma motion_fill (x : ClosedTerm X True u)
    (p : AdmissibleSweepTerm c V g (z.fill x)) :
    MovingContext.fill (L.motion d hz b h) (TermPath.const 0 1 x) =
      L.path d p b h := by
  refine TermPath.ext (funext fun r => markedWire_ext ?_)
  rw [path_markedWire, markedWire_fill]
  refine (markedWire_fill _ _).trans ?_
  rw [motion_markedWire, motion_e, MarkedWire.push_add, MarkedWire.push_push, add_assoc]
  rfl

end Leg

/-- Carry an arbitrary arrow in a coupon slot. -/
lemma transportable_draw (D : Transport W g) (d : Portless s)
    {z : Context X True u (vacuumStrip U)} (hz : AdmissibleSweepTerm c V g z)
    (f : Arrow C u) (a b) :
    Transportable (c := c) (V := V) D d (z := z.fill f.src) (y := z.fill f.tgt) a b
      (W.applyContext z f) where
  route := (W.applyContext z f).route
  across L x h := by
    have r := D.transportId_movingContext (L.motion d hz x h) f
    rw [L.motion_fill d hz x h _ b, L.motion_fill d hz x h _ a, L.motion_lo, L.motion_hi,
      W.applyContext_pre, W.applyContext_pre] at r
    exact r

def slot_path {p q : P} (A : Window N M) (d : Portless s)
    (b : ClosedTerm X True s) (h : Separated (fullSupport b) A.support)
    (x : ClosedPath X g (fun _ => vac N) p q) : ClosedPath X g (fun _ => s) p q :=
  MovingContext.fill (TermPath.const p q (A.port d b h)) x

lemma slot_path_markedWire {p q : P} (A : Window N M) (d : Portless s)
    (b : ClosedTerm X True s) (h : Separated (fullSupport b) A.support)
    (x : ClosedPath X g (fun _ => vac N) p q) (r) :
    markedWire ((slot_path A d b h x).atP r) =
      markedWire b + (markedWire (x.atP r)).push A.e :=
  (markedWire_fill (changeSeparation g (A.port d b h)) _).trans
    (congrArg (· + _) (A.markedWire_port d b h))

lemma slot_path_run (D : Transport W g) {p q : P} (A : Window N M) (d : Portless s)
    (b : ClosedTerm X True s) (h : Separated (fullSupport b) A.support)
    (x : ClosedPath X g (fun _ => vac N) p q) :
    D.transportId (slot_path A d b h x) = W.applyContext (A.port d b h) (D.transportId x) :=
  D.transportId_fill ..

def AdmissiblePath (c : Sweep.Slots U M) (V : SupportPair M.inside.X)
    {p q : P} (x : ClosedPath X g (fun _ => vacuumStrip U) p q) :=
  safe c V (Sweep.area x.atP)

namespace AdmissiblePath
variable {p q : P} {x : ClosedPath X g (fun _ => vacuumStrip U) p q}

lemma safe (h : AdmissiblePath c V x) : Sweep.safe c V (Sweep.area x.atP) := h

lemma symm (h : AdmissiblePath c V x) : AdmissiblePath c V x.symm := h

lemma lo (h : AdmissiblePath c V x) : AdmissibleSweepTerm c V g x.lo :=
  h.safe.mono (footprint_area x.atP p)

lemma hi (h : AdmissiblePath c V x) : AdmissibleSweepTerm c V g x.hi :=
  h.safe.mono (footprint_area x.atP q)

/-- The transport arrow of an admissible path can be moved between windows. -/
lemma transportable (a : AdmissiblePath c V x) (D : Transport W g) (d : Portless s) :
    Transportable D d a.lo a.hi (D.transportId x) where
  route := D.route_transportId _
  across {i j} L b h := by
    obtain ⟨_, pp, w⟩ :=
      slotMotion d L.span (x.plot.reindex (Topology.Prism.snd Topology.Prism.interval P))
      (a.safe.mono (area_pull _ _)) ((SmoothIntervals.edge i j).pull (Topology.Prism.fst _ _))
      (fun _ => Interval.move_le le_sup_left le_sup_right _) b h
    have eq (p : Topology.Prism.interval) (q : P) := w (Topology.Prism.pair p q)
    change ∀ p q, _ = markedWire b + (markedWire (x.atP q)).push (c.window (i.move j p)).e at eq
    have r := (D.parallel_square
      (L.path d a.lo b h) (L.path d a.hi b h)
      (slot_path (c.window i) d b (h.mono le_rfl L.start) x)
      (slot_path (c.window j) d b (h.mono le_rfl L.stop) x)
      pp
      (fun _ => markedWire_ext (by rw [eq, Leg.path_markedWire, markedWire_lo]))
      (fun _ => markedWire_ext (by rw [eq, Leg.path_markedWire, markedWire_hi]))
      (fun _ => markedWire_ext (by rw [eq, slot_path_markedWire, Interval.move_zero]))
      (fun _ => markedWire_ext (by rw [eq,slot_path_markedWire,Interval.move_one]))).balance
    rw [slot_path_run, slot_path_run] at r
    exact r

end AdmissiblePath

end Sweep

end

end OAI.Geometry.ExoticSphere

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

structure OrderedIntervals where
  l : Interval
  r : Interval
  left : l ≤ 1
  right : r ≤ 1
  separated : l.Before r

namespace OrderedIntervals
variable (T : OrderedIntervals)

lemma has_pair : Nonempty OrderedIntervals :=
  let ⟨t, e⟩ := OrderedTriple.onto 1
  ⟨t.l, t.r, t.lh.trans_eq e, t.rh.trans_eq e, t.lr⟩

lemma low (i : Interval) : i*T.l ≤ i := i.mul_le_self T.left

lemma high (i : Interval) : i*T.r ≤ i := i.mul_le_self T.right

lemma before (i : Interval) : (i*T.l).Before (i*T.r) := T.separated.mul i

lemma left_before (e : j.Before i) :
    (i*T.l ⊔ j*T.l).Before (i*T.r) :=
  (T.before i).supL (e.mono (T.low _) (T.high _))

lemma right_after (e : j.Before i) :
    (j*T.l).Before (i*T.r ⊔ j*T.r) :=
  (e.mono (T.low _) (T.high _)).supR (T.before j)

abbrev windowPair (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] :=
  pairSlots U T.left T.right T.separated

def stack (x y : ClosedTerm X True (vacuumStrip U)) :=
  (T.windowPair U).pair x y

lemma push (c : Sweep.Slots U M) (o : c.ok i) (x y : ClosedTerm X True (vacuumStrip U)) :
    (markedWire (T.stack x y)).push (c.window i).e =
      (markedWire x).push (c.window (i*T.l)).e + (markedWire y).push (c.window (i*T.r)).e := by

  rw [stack, WindowPair.markedWire_pair, Window.markedWire_up, Window.markedWire_up,
      MarkedWire.push_add,
    MarkedWire.push_push, MarkedWire.push_push, ← c.mul_window o T.left, ← c.mul_window o T.right]
  rfl

end OrderedIntervals

variable {c : Sweep.Slots U M} {V : SupportPair M.inside.X}
    {x y : ClosedTerm X True (vacuumStrip U)}

lemma AdmissibleSweepTerm.stack (hx : AdmissibleSweepTerm c V g x) (hy : AdmissibleSweepTerm c V g y)
    (T : OrderedIntervals) :
    AdmissibleSweepTerm c V g (T.stack x y) := by
  rw [AdmissibleSweepTerm, OrderedIntervals.stack, WindowPair.allowedSupport_pair]
  exact (hx.frame T.left).safe.sup (hy.frame T.right).safe

lemma SmoothWindows.separated
    {A : P → Window N M} {B : P → Window R M}
    (h : SmoothWindows A) (k : SmoothWindows B)
    (d : ∀ p, Separated (A p).support (B p).support) :
    Separated (Window.span A) (Window.span B) := by
  refine Separated.boxes h.graph_open.isOpen_range k.graph_open.isOpen_range
    (disjoint_left.mpr ?_)
  rintro _ ⟨⟨p, x⟩, rfl⟩ ⟨⟨q, y⟩, e⟩
  cases (show q = p from congrArg Prod.fst e)
  exact disjoint_left.mp (d _).high ⟨x, rfl⟩ ⟨y, congrArg Prod.snd e⟩

lemma Window.path_up (A : P → Window N M) (x : P → ClosedTerm X g (vac N)) :
    familyFootprint (fun p => (A p).up (x p)) ≤ Window.span A :=
  familyFootprint_le (fun p => ((A p).fullSupport_up _).trans (Window.slice A p))

lemma exists_termPlot_push_pair (d : Portless s)
    (hx : AdmissibleSweepTerm c V g x) (hy : AdmissibleSweepTerm c V g y)
    (o : c.ok i)
    {a b : P → Interval} (pa : SmoothIntervals a) (pb : SmoothIntervals b)
    (m : ∀ p, a p ≤ i) (n : ∀ p, b p ≤ i)
    (e : ∀ p, (a p).Before (b p))
    (z : ClosedTerm X True s) (h : Separated (fullSupport z) (V ⊓ (c.window i).support)) :
    ∃ f : P → ClosedTerm X g s, TermPlot f ∧
      ∀ p, markedWire (f p) = markedWire z +
        ((markedWire x).push (c.window (a p)).e + (markedWire y).push (c.window (b p)).e) := by
  have u := pa.window c o m
  have v := pb.window c o n
  let r := (u.separated v (fun p => c.separated o (m p) (n p) (e p))).mono
    (Window.path_up _ (fun _ => changeSeparation g x)) (Window.path_up _ (fun _ => changeSeparation g y))
  have w := superpose_smoothFamily (fun _ => Portless.vacuum d.ne)
    (u.up (TermPlot.const _)) (v.up (TermPlot.const _)) r
  obtain ⟨_, pp, q⟩ := transportable_of_motion d z w (by
    rw [area_superpose _ r]
    exact h.mono le_rfl (sup_le
      (area_slots (hx.safe.mono (area_const (changeSeparation g x))) o pa m)
      (area_slots (hy.safe.mono (area_const (changeSeparation g y))) o pb n)))
  exact ⟨_, pp, fun p => by
    rw [q, markedWire_superpose, Window.markedWire_up, Window.markedWire_up]
    rfl⟩

namespace Leg

variable (L : Leg c V i j) (T : OrderedIntervals) (e : j.Before i)

include L

lemma low : Leg c V (i*T.l) (j*T.l) := L.mono (T.low i) (T.low j)

lemma high : Leg c V (i*T.r) (j*T.r) := L.mono (T.high i) (T.high j)

variable (d : Portless s) (b : ClosedTerm X True s)
    (h : Separated (fullSupport b) (totalSupportSupport c V i j))

include d h

lemma startHigh : BackgroundSlot c b (i*T.r) :=
  have p : BackgroundSlot c b i := ⟨d, L.lo.ok, h.mono le_rfl L.start⟩
  p.mono (T.high _)

lemma finishLow : BackgroundSlot c b (j*T.l) :=
  have p : BackgroundSlot c b j := ⟨d, L.hi.ok, h.mono le_rfl L.stop⟩
  p.mono (T.low _)

include e

lemma low_separated (y) :
    Separated (fullSupport ((L.startHigh T d b h).add y)) (totalSupportSupport c V (i*T.l)
        (j*T.l)) :=
  (L.startHigh T d b h).separated_add
    (h.mono le_rfl (L.support_mono
      ((T.low i).trans le_sup_left) ((T.low j).trans le_sup_right)))
    ((c.separated L.span (sup_le_sup (T.low i) (T.low j))
      ((T.high i).trans le_sup_left) (T.left_before e)).symm.mono le_rfl inf_le_right)
    y

lemma high_separated (x) :
    Separated (fullSupport ((L.finishLow T d b h).add x)) (totalSupportSupport c V (i*T.r)
        (j*T.r)) :=
  (L.finishLow T d b h).separated_add
    (h.mono le_rfl (L.support_mono
      ((T.high i).trans le_sup_left) ((T.high j).trans le_sup_right)))
    ((c.separated L.span ((T.low j).trans le_sup_right)
      (sup_le_sup (T.high i) (T.high j)) (T.right_after e)).mono le_rfl inf_le_right)
    x

omit L d h e in
private lemma tri_mem (D : Transport W g) (bottom right top : MotionPath X g s)
    {f : ParameterSquare → ClosedTerm X g s} (pp : TermPlot f)
    (b : ∀ p, markedWire (f (Topology.Prism.pair p 0)) = markedWire (bottom.atP p))
    (r : ∀ q, markedWire (f (Topology.Prism.pair 1 q)) = markedWire (right.atP q))
    (t : ∀ p, markedWire (f (Topology.Prism.pair p 1)) = markedWire (top.atP p))
    (l : ∀ q, markedWire (f (Topology.Prism.pair 0 q)) = markedWire (f (Topology.Prism.pair 0 1)))
    {a c : Step C s}
    (m : D.transportId bottom ∈ a) (n : D.transportId right ∈ c) :
    D.transportId top ∈ c * a := by
  rw [triangle D bottom right top pp b r t l]
  exact Step.mul_mem n m (markedWire_ext (((r 0).symm.trans (b 1))))

omit h in
lemma stagger (D : Transport W g)
    (hx : AdmissibleSweepTerm c V g x) (hy : AdmissibleSweepTerm c V g y) :
    L.walk D d (hx.stack hy T) ≤
      (L.high T).walk D d hy * (L.low T).walk D d hx := by
  apply Step.le
  rintro _ ⟨z, p, rfl⟩
  obtain ⟨_, pp, w⟩ := exists_termPlot_push_pair d hx hy L.span
    (SmoothIntervals.tri (i*T.l) (j*T.l) (j*T.l))
    (SmoothIntervals.tri (i*T.r) (i*T.r) (j*T.r))
    (Interval.tri_le ((T.low i).trans le_sup_left)
      ((T.low j).trans le_sup_right) ((T.low j).trans le_sup_right))
    (Interval.tri_le ((T.high i).trans le_sup_left)
      ((T.high i).trans le_sup_left) ((T.high j).trans le_sup_right))
    ((T.before i).tri (e.mono (T.low j) (T.high i)) (T.before j)) z p
  refine tri_mem D
    ((L.low T).path d hx _ (L.low_separated T e d z p y))
    ((L.high T).path d hy _ (L.high_separated T e d z p x))
    (L.path d (hx.stack hy T) z p) pp ?_ ?_ ?_ ?_
    ((L.low T).walk_mem ..) ((L.high T).walk_mem ..)
  · intro; rw [w, Interval.tri_bottom, Interval.tri_bottom, Interval.move_self, path_markedWire,
      BackgroundSlot.markedWire_add, Window.markedWire_up]; abel
  · intro; rw [w, Interval.tri_right, Interval.tri_right, Interval.move_self, path_markedWire,
      BackgroundSlot.markedWire_add, Window.markedWire_up, add_assoc]
  · intro; rw [w, Interval.tri_top, Interval.tri_top, path_markedWire, T.push c
      (c.mono L.span (Interval.move_le le_sup_left le_sup_right _)),
      Interval.move_mul, Interval.move_mul]
  · intro; rw [w, w]; simp only [Interval.tri_left]

end Leg

end Sweep

end

end OAI.Geometry.ExoticSphere
