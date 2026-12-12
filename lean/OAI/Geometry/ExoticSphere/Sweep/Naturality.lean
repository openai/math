import OAI.Geometry.ExoticSphere.Sweep.AdditiveTrace

/-!
Compare the local trace before and after applying a map that preserves insertion, transport and
duality.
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

variable {M' N' : Manifold.Collars.CollaredPiece 2} {s' : Skein.WeightedTangle.Site M'}
  {Y : Labels} {g' : Prop} {C' : Interpretation Y} {W' : FunctorialAction C'}
  {D : Transport W g} {D' : Transport W' g'} {U' : Manifold.Collars.OrientedManifold 2}
    [Nonempty U'.X]

structure MotionMap (D : Transport W g) (D' : Transport W' g') (s : Skein.WeightedTangle.Site M)
    (s' : Skein.WeightedTangle.Site M') where
  raw : MarkedWire X M → MarkedWire Y M'
  obj : ClosedTerm X True s → ClosedTerm Y True s'
  map_support (x) : raw (markedWire x) = markedWire (obj x)
  map : Arrow C s → Arrow C' s'
  src (f) : (map f).src = obj f.src
  tgt (f) : (map f).tgt = obj f.tgt
  mul (f h : Arrow C s) (e : f.src = h.tgt) : map (f * h) = map f * map h
  smul (k : ℂ) (f) : map (k • f) = k • map f
  grade {f : Arrow C s} {d} : f.grade d → (map f).grade d

  run {P : Topology.Prism} {p q : P} (x : ClosedPath X g (fun _ => s) p q)
      (x' : ClosedPath Y g' (fun _ => s') p q)
      (e : ∀ r, raw (markedWire (x.atP r)) = markedWire (x'.atP r)) :
    map (D.transportId x) = D'.transportId x'

structure WindowCompatibility (F : MotionMap D D' s s')
    (G : MotionMap D D' (vac N) (vac N')) (A : Window N M)
    (A' : Window N' M') : Prop where
  load (x y) :
    F.raw (markedWire x + (markedWire y).push A.e) =
      markedWire (F.obj x) + (markedWire (G.obj y)).push A'.e
  draw (d : Portless s) (d' : Portless s')
      {x x'} (e : F.obj x = x') (sep sep') (f) :
    F.map (W.applyContext (A.port d x sep) f) = W'.applyContext (A'.port d' x' sep') (G.map f)

structure DualCompatibility (F : MotionMap D D' (vacuumStrip U) (vacuumStrip U')) : Prop where
  empty' : F.obj (empty X True _) = empty Y True _
  inner {i k : Interval} (h : i ≤ k) : WindowCompatibility F F (inside U k i) (inside U' k i)

lemma WindowCompatibility.lift {F : MotionMap D D' (vac M) (vac M')}
    {G : MotionMap D D' (vac N) (vac N')} {A : Window N M} {A' : Window N' M'}
    (h : WindowCompatibility F G A A') (he : F.obj (empty X True _) = empty Y True _)
    (y) :
    F.raw ((markedWire y).push A.e) = (markedWire (G.obj y)).push A'.e := by
  have eq := h.load (empty X True _) y
  rwa [he, markedWire_empty, markedWire_empty, zero_add, zero_add] at eq

namespace DualCompatibility
variable {F : MotionMap D D' (vacuumStrip U) (vacuumStrip U')} (h : DualCompatibility F)
include h

lemma up (e : i ≤ k) (z) :
    F.obj ((inside U k i).up z) = (inside U' k i).up (F.obj z) := by
  apply markedWire_ext
  rw [← F.map_support, Window.markedWire_up, Window.markedWire_up]
  exact (h.inner e).lift h.empty' z

lemma pair (a : i ≤ k) (b : j ≤ k) (m : i.Before j) (z y) :
    F.obj ((pairSlots U a b m).pair z y) =
      (pairSlots U' a b m).pair (F.obj z) (F.obj y) := by
  apply markedWire_ext
  rw [← F.map_support, WindowPair.markedWire_pair, WindowPair.markedWire_pair]
  change F.raw (markedWire ((inside U k i).up z) + markedWire ((inside U k j).up y)) =
    markedWire ((inside U' k i).up (F.obj z)) + markedWire ((inside U' k j).up (F.obj y))
  rw [Window.markedWire_up (inside U k j), Window.markedWire_up (inside U' k j),
    (h.inner b).load, h.up a]

lemma directPath (t : OrderedTriple) (z) :
    F.map (D.transportId (t.directPath g z)) = D'.transportId (t.directPath g' (F.obj z)) := by
  refine F.run _ _ (fun r => ?_)
  rw [OrderedTriple.directPath, OrderedTriple.directPath, movingWindowPath_markedWire,
      movingWindowPath_markedWire]
  exact (h.inner (Interval.move_le t.rh t.lh r)).lift h.empty' z

variable {z : ClosedTerm X True (vacuumStrip U)} (A : DualPair C t z)

def dualPair : DualPair C' t (F.obj z) where
  spectator := F.obj A.spectator
  eta := F.map A.eta
  eps := F.map A.eps
  birth := by
    rw [Arrow.Route, F.src, F.tgt, A.birth.1, A.birth.2, h.empty']
    exact ⟨rfl, h.pair ..⟩
  death := by
    rw [Arrow.Route, F.src, F.tgt, A.death.1, A.death.2, h.empty']
    exact ⟨h.pair .., rfl⟩
  degree := A.degree
  homDegree_zero := A.homDegree_zero
  grade_eta := F.grade A.grade_eta
  grade_eps := F.grade A.grade_eps

lemma after (t : OrderedTriple) (z : _) (f) :
    F.map (W.applyContext (t.after z) f) = W'.applyContext (t.after (F.obj z)) (F.map f) := by
  unfold OrderedTriple.after WindowPair.right WindowPair.left
  apply (h.inner t.last_le).draw
  exact h.up t.lh z

lemma before (t : OrderedTriple) (z : _) (f) :
    F.map (W.applyContext (t.before z) f) = W'.applyContext (t.before (F.obj z)) (F.map f) := by
  unfold OrderedTriple.before WindowPair.left
  apply (h.inner t.first_le).draw
  exact h.up t.rh z

lemma snake :
    F.map (A.snake W) = (h.dualPair A).snake W' := by
  unfold DualPair.snake OrderedTriple.zigzag
  rw [F.mul _ _ (A.join W), h.after, h.before]
  rfl

variable {A}

lemma scale {r} (n : A.ScaledSnake D r) : (h.dualPair A).ScaledSnake D' r := by
  rw [DualPair.ScaledSnake, ← h.snake, n, F.smul, h.directPath]

lemma snakeIdentity (n : A.SnakeIdentity D) : (h.dualPair A).SnakeIdentity D' := by
  rw [DualPair.SnakeIdentity, ← h.snake, n, h.directPath]

end DualCompatibility

structure SweepCompatibility
    (B : SweepRegion X U s) (B' : SweepRegion Y U' s')
    (F : MotionMap D D' (vacuumStrip U) (vacuumStrip U'))
    (L : MotionMap D D' s s') : Prop extends DualCompatibility F where
  background : L.obj B.background = B'.background
  outer {i : Interval} (h : Interval.Short i) : WindowCompatibility L F (B.slots.window i) (B'.slots.window i)

namespace SweepCompatibility

variable {B : SweepRegion X U s} {B' : SweepRegion Y U' s'}
  {F : MotionMap D D' (vacuumStrip U) (vacuumStrip U')}
  {L : MotionMap D D' s s'}
  (r : SweepCompatibility B B' F L)
  {z : ClosedTerm X True (vacuumStrip U)}
  (h : B.admissibleInterval t.hull) (h' : B'.admissibleInterval t.hull)
  (hz : B.Allows g z) (hz' : B'.Allows g' (F.obj z))

include r
lemma waiting (y) :
    L.obj (B.stationarySpectator h y) = B'.stationarySpectator h' (F.obj y) := by
  apply markedWire_ext
  rw [← L.map_support, SweepRegion.stationarySpectator, SweepRegion.stationarySpectator,
      BackgroundSlot.markedWire_nestedDuals, BackgroundSlot.markedWire_nestedDuals,
    Window.markedWire_up, Window.markedWire_up, (r.outer (h.short.mono t.mh)).load, r.background]

omit r in
private lemma transportPath (y p) :
    markedWire ((B.sweepPath h y hz).atP p) =
      markedWire (B.stationarySpectator h y) + (markedWire z).push
        (B.slots.window (t.l.move t.r.dn p)).e := by
  rw [SweepRegion.sweepPath_markedWire, SweepRegion.stationarySpectator,
      BackgroundSlot.markedWire_nestedDuals]

lemma sweepPath (y) :
    L.map (D.transportId (B.sweepPath h y hz)) =
      D'.transportId (B'.sweepPath h' (F.obj y) hz') := by
  refine L.run _ _ (fun p => ?_)
  rw [transportPath, transportPath, (r.outer (h.long.short.mono
    (Interval.move_le le_sup_left le_sup_right p))).load, r.waiting h h']

lemma slot (a : B.admissibleInterval i) (a' : B'.admissibleInterval i) (f) :
    L.map (W.applyContext (B.backgroundSlot a).slot f) =
      W'.applyContext (B'.backgroundSlot a').slot (F.map f) :=
  (r.outer a.short).draw _ _ r.background _ _ f

lemma traceStroke (A : DualPair C t z) :
    L.map (A.traceStroke D B h hz) = (r.dualPair A).traceStroke D' B' h' hz' := by
  have a := A.enter_route W (B.backgroundSlot h)
  have b := A.sweepArrow_route D B h hz
  have c := A.exit_route W (B.backgroundSlot h)
  rw [DualPair.traceStroke, L.mul _ _ ((c.mul b).join a), L.mul _ _ (c.join b),
      DualPair.traceStroke]
  exact congrArg₂ (· * ·)
    (congrArg₂ (· * ·)
      (r.slot (h.mono t.last_le) (h'.mono t.last_le) A.eps)
      (r.sweepPath h h' hz hz' A.spectator))
    (r.slot (h.mono t.first_le) (h'.mono t.first_le) A.eta)

lemma map_sweepTrace (v : TraceExists D B) (v' : TraceExists D' B')
    (gaps : ∃ i, B.admissibleInterval i ∧ B'.admissibleInterval i)
    {z' : ClosedTerm Y True (vacuumStrip U')} (hz : B.Allows g z) (hz' : B'.Allows g' z')
    (e : F.obj z = z') :
    L.map (B.endStroke (sweepTrace D B z)) = B'.endStroke (sweepTrace D' B' z') := by
  subst z'
  obtain ⟨i, a, b⟩ := gaps
  obtain ⟨t, h, f⟩ := SweepRegion.has_orderedTriple a
  have h' : B'.CanEnlarge t.hull := ⟨i, a.short, b, f⟩
  obtain ⟨A, n⟩ := v.hasDuals t z
  rw [← v.traceStroke hz h n, r.traceStroke h.admissibleInterval h'.admissibleInterval hz hz',
      v'.traceStroke hz' h' (r.snakeIdentity n)]

end SweepCompatibility

lemma AdmissibleSweepTerm.ease {c : Sweep.Slots U M} {V}
    {z : Term X True sites (vacuumStrip U)} (p : AdmissibleSweepTerm c V True z) (g : Prop) :
    AdmissibleSweepTerm c V g z := by
  apply p.safe.mono
  rw [allowedSupport, allowedSupport, RawSupport.footprint_pos trivial]
  exact RawSupport.footprint_fullSupport

lemma restrictRegular_scale (D : Transport W g) {z : ClosedTerm X True (vacuumStrip U)}
    (A : DualPair C t z) (r : ℂ) :
    A.ScaledSnake D.regular r ↔ A.ScaledSnake D r := by
  have e : TermPath.loosen (t.directPath True z) = t.directPath g z := by
    refine TermPath.ext (funext fun _ => markedWire_ext ?_)
    change markedWire ((t.directPath True z).atP _) = _
    rw [OrderedTriple.directPath, OrderedTriple.directPath, movingWindowPath_markedWire,
        movingWindowPath_markedWire]
  unfold DualPair.ScaledSnake
  rw [← e]; rfl

lemma restrictRegular_snakeIdentity (D : Transport W g) {z : ClosedTerm X True (vacuumStrip U)}
    (A : DualPair C t z) :
    A.SnakeIdentity D.regular ↔ A.SnakeIdentity D := by
  rw [← A.scaledSnake_one, restrictRegular_scale, A.scaledSnake_one]

lemma restrictRegular_hasDuals (D : Transport W g) (U : Manifold.Collars.OrientedManifold 2)
    [Nonempty U.X] :
    HasDuals D.regular U ↔ HasDuals D U := by simp only [HasDuals,restrictRegular_snakeIdentity]

lemma TraceExists.restrictRegular {B : SweepRegion X U s} (v : TraceExists D B) :
    TraceExists D.regular B :=
  ⟨(restrictRegular_hasDuals ..).mpr v.hasDuals, v.has⟩

lemma restrictRegular_traceStroke (D : Transport W g) {z : ClosedTerm X True (vacuumStrip U)}
    (A : DualPair C t z) (B : SweepRegion X U s) (h : B.admissibleInterval t.hull)
    (hz : B.Allows True z) :
    A.traceStroke D.regular B h hz = A.traceStroke D B h (hz.ease g) := by
  have e : TermPath.loosen (B.sweepPath h A.spectator hz) =
      B.sweepPath h A.spectator (hz.ease g) := by
    refine TermPath.ext (funext fun _ => markedWire_ext ?_)
    change markedWire ((B.sweepPath h A.spectator hz).atP _) = _
    rw [SweepRegion.sweepPath_markedWire, SweepRegion.sweepPath_markedWire]
  unfold DualPair.traceStroke DualPair.sweepArrow
  rw [← e]; rfl

lemma TraceExists.restrictRegular_sweepTrace {B : SweepRegion X U s} (v : TraceExists D B)
    {z : ClosedTerm X True (vacuumStrip U)} (hz : B.Allows True z) :
    sweepTrace D.regular B z = sweepTrace D B z := by
  obtain ⟨t, h⟩ := v.exists_gap
  obtain ⟨A, n⟩ := v.restrictRegular.hasDuals t z
  apply B.endStroke_injective C
  rw [← v.restrictRegular.traceStroke hz h n, restrictRegular_traceStroke,
      v.traceStroke _ h ((restrictRegular_snakeIdentity ..).mp n)]

namespace ChangeMotion
variable {E : Interpretation X} {V : FunctorialAction E}
    {d : Transport V g} (p : TransportMap D d (.id X g))

def motionMap : MotionMap D d s s where
  raw := id
  obj := id
  map_support _ := rfl
  map := p.mapArrow
  src := p.src_mapArrow
  tgt := p.tgt_mapArrow
  mul := p.mapArrow_mul
  smul := p.mapArrow_smul
  grade := p.grade_mapArrow
  run x x' e := by
    cases TermPath.ext (a := x) (b := x') (funext fun r => markedWire_ext (e r))
    exact p.mapArrow_transportId x

lemma windowCompatibility (s : Skein.WeightedTangle.Site M) (A : Window N M) :
    WindowCompatibility (motionMap p (s := s)) (motionMap p) A A where
  load _ _ := rfl
  draw _ _ _ _ e _ _ f := by
    cases e
    exact p.action _ f

lemma dualCompatibility : DualCompatibility (motionMap p (s := vacuumStrip U)) where
  empty' := rfl
  inner _ := windowCompatibility ..

lemma sweepCompatibility (B : SweepRegion X U s) :
    SweepCompatibility B B (motionMap p) (motionMap p) where
  toDualCompatibility := dualCompatibility p
  background := rfl
  outer _ := windowCompatibility ..

variable {z : ClosedTerm X True (vacuumStrip U)} (A : DualPair C t z)

def dualPair : DualPair E t z := (dualCompatibility p).dualPair A

lemma snakeIdentity {A : DualPair C t z} (n : A.SnakeIdentity D) :
    (dualPair p A).SnakeIdentity d := (dualCompatibility p).snakeIdentity n

lemma scale {A : DualPair C t z} {r} (n : A.ScaledSnake D r) :
    (dualPair p A).ScaledSnake d r := (dualCompatibility p).scale n

include p in
lemma hasDuals (h : HasDuals D U) : HasDuals d U :=
  fun t z => let ⟨_, n⟩ := h t z; ⟨_, snakeIdentity p n⟩

lemma over_sweepTrace {B : SweepRegion X U s} (v : TraceExists D B) (hz : B.Allows g z) :
    p.mapArrow (B.endStroke (sweepTrace D B z)) = B.endStroke (sweepTrace d B z) :=
  (sweepCompatibility p B).map_sweepTrace v ⟨hasDuals p v.hasDuals, v.has⟩
    (v.has.imp fun _ h => ⟨h, h⟩) hz hz rfl

end ChangeMotion

def stripWindow (p : Manifold.Collars.OrientedEmbedding U U') : Window U.cylinder U'.cylinder :=
  ⟨onStrip p, cylinder_hasInterior U⟩

namespace DiagramAction
variable (D : Transport W g) (c : Context X True s s')

def motionMap : MotionMap D D s s' where
  raw a := markedWire c + a.push (c.placements ())
  obj := c.fill
  map_support x := (markedWire_fill c x).symm
  map := W.applyContext c
  src := W.src_applyContext c
  tgt := W.tgt_applyContext c
  mul := W.applyContext_mul c
  smul := W.applyContext_smul c
  grade := W.grade_applyContext c
  run x y e := by
    rw [← D.transportId_fill x c]
    apply congrArg D.transportId
    refine TermPath.ext (funext fun r => markedWire_ext ?_)
    rw [← e]
    exact markedWire_fill _ _

lemma windowCompatibility (H : Window N N') (A : Window N M) (A' : Window N' M')
    (sq : A.e.comp (c.placements ()) = H.e.comp A'.e) :
    WindowCompatibility (motionMap D c) (motionMap D (H.hole X True)) A A' where
  load x y := by
    change markedWire c + _ = markedWire (c.fill x) + (markedWire ((H.hole X True).fill y)).push _
    rw [markedWire_fill, H.fill, H.markedWire_up, MarkedWire.push_add, MarkedWire.push_push,
        MarkedWire.push_push, sq, add_assoc]

  draw d d' x x' e sep sep' f := by
    change W.applyContext c _ = W.applyContext _ (W.applyContext (H.hole X True) f)
    change c.fill x = x' at e
    rw [← W.applyContext_pre, ← W.applyContext_pre]
    refine congrArg (fun b => W.applyContext b f) (term_ext ?_ ?_)
    · rw [markedWire_pre, markedWire_pre, Window.markedWire_port, Window.markedWire_port,
          H.markedWire_hole,
        MarkedWire.push_zero, add_zero, ← e, markedWire_fill]
    · funext i; cases i
      rw [Context.pre_e, Context.pre_e, Window.port_e, Window.port_e, Window.hole_e, sq]

variable (p : Manifold.Collars.OrientedEmbedding U U')

abbrev extendMap := motionMap D ((stripWindow p).hole X True)

lemma dualCompatibility : DualCompatibility (extendMap D p) where
  empty' := ((stripWindow p).fill _).trans (stripWindow p).up_empty
  inner _ := windowCompatibility D _ _ _ _ (by rw [Window.hole_e]; exact (onStrip_rescaleSlot ..).symm)

lemma sweepCompatibility {B : SweepRegion X U s} {B' : SweepRegion X U' s'}
    (b : c.fill B.background = B'.background)
    (e : B.annularChart.post (c.placements ()) = B'.annularChart.pre p) :
    SweepCompatibility B B' (extendMap D p) (motionMap D c) where
  toDualCompatibility := dualCompatibility D p
  background := b
  outer {i} _ := windowCompatibility D c _ _ _ (congrArg (fun x => AnnularChart.slot x i) e)

end DiagramAction

lemma TraceExists.draw {B : SweepRegion X U s} {B' : SweepRegion X U s'}
    (v : TraceExists D B) (v' : TraceExists D B')
    (gaps : ∃ i, B.admissibleInterval i ∧ B'.admissibleInterval i)
    (c : Context X True s s') (b : c.fill B.background = B'.background)
    (e : B.annularChart.post (c.placements ()) = B'.annularChart)
    {z : ClosedTerm X True (vacuumStrip U)} (hz : B.Allows g z) (hz' : B'.Allows g z) :
    W.applyContext c (B.endStroke (sweepTrace D B z)) = B'.endStroke (sweepTrace D B' z) := by
  refine (DiagramAction.sweepCompatibility D c (.refl U) b e).map_sweepTrace v v' gaps hz hz' ?_
  exact ((stripWindow (.refl U)).fill _).trans (Window.up_id _ z)

lemma TraceExists.onStrip {B : SweepRegion X U s} {B' : SweepRegion X U' s}
    (v : TraceExists D B) (v' : TraceExists D B')
    (gaps : ∃ i, B.admissibleInterval i ∧ B'.admissibleInterval i)
    (p : Manifold.Collars.OrientedEmbedding U U') (b : B.background = B'.background)
    (e : B.annularChart = B'.annularChart.pre p)
    {z : ClosedTerm X True (vacuumStrip U)} {z' : ClosedTerm X True (vacuumStrip U')}
    (hz : B.Allows g z) (hz' : B'.Allows g z')
    (r : (stripWindow p).up z = z') :
    B.endStroke (sweepTrace D B z) = B'.endStroke (sweepTrace D B' z') := by
  rw [← W.applyContext_id (B.endStroke _)]
  refine (DiagramAction.sweepCompatibility D (Context.id X s) p ((Context.fill_id _).trans b)
      ?_).map_sweepTrace
    v v' gaps hz hz' (((stripWindow p).fill z).trans r)
  rw [Context.id_e]
  exact e

end Sweep

end

end OAI.Geometry.ExoticSphere
