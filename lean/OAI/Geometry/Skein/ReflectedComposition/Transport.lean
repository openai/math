import OAI.Geometry.Skein.DualityTests
import OAI.Geometry.Skein.ReflectedComposition.SlotCompression

/-!
The pointed cospan of a reflected pair transports along paths of labels. Transport respects
reparametrization, horizontal placement and changes of phase.
-/

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}
open MirrorComparison
variable {P : Topology.Prism} (a : Color h Y P)

abbrev fixedDouble := eraseSpacing h Y ⋙ doubleToFixed h Y

lemma fixedDoubleS (h) (Y : I → Manifold.Collars.OrientedManifold 2) :
    PreservesCuts (fixedDouble (h := h) (Y := Y)) :=
  (eraseSpacingS h Y).comp (doubleToFixedS h Y)

lemma fixedDouble_map {x y : SpacedBoundaries h Y} (f : x ⟶ y) :
    (fixedDouble.map f).val = (eraseSpacing h Y).map ((doubleFunctor h Y .spaced).map f) :=
  (forgetHeights_doubleFunctor_map f).symm

abbrev fixedCospanSource := fixedDouble.obj (MirrorComparison.singleton a)

abbrev fixedCospanTarget : FixedDiagrams h Y :=
  ⟨(eraseSpacing h Y).obj (singletonTest a).tgt, rfl⟩

abbrev fixedCospanBase := fixedDouble.obj (singletonTest a).base

lemma fixedCospan_base_empty : IsEmpty (Slot (fixedCospanBase a)) :=
  (fixedDoubleS h Y).blank _ (singletonTest a).emptyBase

lemma verticalPlain_stack : VerticalPlain ((eraseSpacing h Y).map (singletonTest a).arrow) where
  vertical := ⟨rfl, rfl⟩
  zeroLog _ := map_zero endValue
  identityPlacement _ := by
    rintro i τ ⟨d, h, rfl⟩
    change _ ∈ [InputRect.arg (P := P) (fun _ => Y a.i) (0 : Fin 2), InputRect.arg (P := P)
        (fun _ => Y a.i) (1 : Fin 2)] at h
    rcases List.mem_cons.mp h with h|h
    · cases h; rfl
    · cases List.mem_singleton.mp h; rfl

lemma verticalPlain_unitOp : VerticalPlain ((eraseSpacing h Y).map (singletonTest a).pointMap) where
  vertical := ⟨rfl, rfl⟩
  zeroLog _ := map_zero endValue
  identityPlacement _ i := Fin.elim0 i

def fixedCospan : PointedCospan (FixedDiagrams h Y) where
  src := fixedCospanSource a
  tgt := fixedCospanTarget a
  base := fixedCospanBase a
  arrow := ⟨(eraseSpacing h Y).map (singletonTest a).arrow,
    (verticalPlain_stack a).toTrivialGeometry.reflect_of_subsingleton_target ((eraseSpacingS h Y).active (singletonTest a).active)
      (inferInstanceAs (Subsingleton (Fin 1)))⟩
  pointMap := ⟨(eraseSpacing h Y).map (singletonTest a).pointMap,
    (verticalPlain_unitOp a).toTrivialGeometry.reflect_of_subsingleton_target ((eraseSpacingS h Y).active (singletonTest a).pointMap_active)
      (inferInstanceAs (Subsingleton (Fin 1)))⟩
  active := (FixedSubcategory.active _).mpr ((eraseSpacingS h Y).active (singletonTest a).active)
  emptyBase := fixedCospan_base_empty a

abbrev arrow {J : Type} [SmallCategory J] [HasProjections J] {x y : J} {f : x ⟶ y}
    (h : Active f) : (⟨x⟩ : ActiveCat J) ⟶ ⟨y⟩ :=
  ⟨f, h⟩

lemma fixedCospan_collar (s : ArityRecursion h Y) :
    s.recursion.PullClosure (arrow (fixedCospan a).active) := by
  apply s.contractRule _ (verticalPlain_stack a) rfl
  intro j
  obtain ⟨k, w⟩ := (FixedSubcategory.active _).mp (fixedCospan a).active (0 : Fin 2)
  rw [Subsingleton.elim (α := Fin 1) j k]
  exact ⟨_, w⟩

lemma fixedCospan_sleeve (s : ArityRecursion h Y) :
    s.recursion.PushClosure (arrow (fixedCospan a).pointMap_active) :=
  s.insertRule _ (verticalPlain_unitOp a) rfl (fun {i} => Fin.elim0 i)

end

end OAI.Geometry.Skein.ReflectedComposition

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}
open MirrorComparison
open scoped OAI.CategoryTheory.DG.GrassmannH
variable {P R : Topology.Prism}

abbrev boundaryColor (Y : I → Manifold.Collars.OrientedManifold 2) (i : I)
    (a : BoundaryPrism h (Y i) P) :
    Color h Y P := ⟨i, a⟩

abbrev emptyContext (h) (Y : I → Manifold.Collars.OrientedManifold 2) (P : Topology.Prism) :
    SpacedBoundaries h Y :=
  includeFiber.obj (Generation.empty h Y P)

abbrev unitArrow (Y : I → Manifold.Collars.OrientedManifold 2) (i : I)
    (p : EndpointFamily h (Y i) P) :
    emptyContext h Y P ⟶ MirrorComparison.singleton (boundaryColor Y i (.unit p)) :=
  includeFiber.map (Generation.through Y i p)

lemma unitArrow_a (Y : I → Manifold.Collars.OrientedManifold 2) (i : I)
    (p : EndpointFamily h (Y i) P) :
    Active (unitArrow Y i p) :=
  singletonS.active (Generation.active_through _ _ _)

abbrev fixedDiagram (E : UnframedDiagram h Y) : SplitDiagram (FixedDiagrams h Y) DGCat :=
  (FixedSubcategory.preservesCuts _).pullObj E

section
variable {W : FramedDiagram h Y} (t : ComparisonSpan W) (a : Color h Y P)

abbrev targetCospan := (fixedCospan a).evalDiagram (fixedDiagram t.E)

variable (d : ((singletonTest a).evalDiagram t.B).src.Obj)

abbrev eraseObj : (targetCospan t a).src.Obj := (t.forgetMap.app (singletonTest a).src).obj d

abbrev output (m : ((singletonTest a).evalDiagram t.B).PointedHom d) :
    (targetCospan t a).PointedHom (eraseObj t a d) :=
  ((singletonTest a).map t.forgetMap).send rfl m

variable {a} {b : Color h Y R} {f : MirrorComparison.singleton a ⟶ MirrorComparison.singleton b}

abbrev mapDouble (hf : Active f) (d : ((singletonTest a).evalDiagram t.B).src.Obj) :
    ((singletonTest b).evalDiagram t.B).src.Obj :=
  (t.B.map ((doubleFunctor_preservesSlots h Y .spaced).active hf)).obj d

end

/-- Presentation of a unary action in `FixedDiagrams`. -/
structure CospanTransport {a : Color h Y P} {b : Color h Y R} (f : MirrorComparison.singleton a ⟶
      MirrorComparison.singleton b)
    extends PointedCospan.Map (fixedCospan a) (fixedCospan b) where
  source_eq : src = fixedDouble.map f

/-- Exact stack input. -/
structure ComposablePair (h) (Y : I → Manifold.Collars.OrientedManifold 2) (P) where
  i : I
  left : BoundaryPrism h (Y i) P
  right : BoundaryPrism h (Y i) P
  joint : left.tgt = right.src

namespace ComposablePair

variable (s : ComposablePair h Y P)

abbrev leftColor : Color h Y P := boundaryColor Y s.i s.left

abbrev rightColor : Color h Y P := boundaryColor Y s.i s.right

abbrev compositeColor : Color h Y P := boundaryColor Y s.i (s.left.seq s.right s.joint)

abbrev both := includeFiber.obj (Generation.pair Y s.i s.left s.right)

abbrev fst : s.both ⟶ MirrorComparison.singleton s.leftColor :=
  includeFiber.map (Generation.cut (Generation.pair Y s.i s.left s.right) (0 : Fin 2))

abbrev snd : s.both ⟶ MirrorComparison.singleton s.rightColor :=
  includeFiber.map (Generation.cut (Generation.pair Y s.i s.left s.right) (1 : Fin 2))

lemma cuts : Cuts s.fst s.snd := by
  refine singletonS.cuts ⟨Generation.projects_cut _, Generation.projects_cut _, ?_⟩
  rw [Generation.live_cut, Generation.live_cut]
  exact show ({1} : Set (Fin 2)) = _ from by ext i; fin_cases i <;> simp

abbrev join : s.both ⟶ MirrorComparison.singleton s.compositeColor :=
  includeFiber.map (Generation.stackFamily Y s.i s.joint)

lemma active : Active s.join := singletonS.active (Generation.active_stackFamily _ _ _)

variable {W : FramedDiagram h Y} (t : ComparisonSpan W)

abbrev Input :=
  (t.B.obj ((doubleFunctor h Y .spaced).obj s.both)).Obj

abbrev splitInput (d : s.Input t) :=
  (t.B.split ((doubleFunctor_preservesSlots h Y .spaced).cuts s.cuts)).obj d

abbrev first (d : s.Input t) : ((singletonTest s.leftColor).evalDiagram t.B).src.Obj :=
  (s.splitInput t d).1

abbrev second (d : s.Input t) : ((singletonTest s.rightColor).evalDiagram t.B).src.Obj :=
  (s.splitInput t d).2

abbrev compositeObj (d : s.Input t) : ((singletonTest s.compositeColor).evalDiagram t.B).src.Obj :=
  (t.B.map ((doubleFunctor_preservesSlots h Y .spaced).active s.active)).obj d

abbrev composed (d : s.Input t) :
    ((fixedDiagram t.E).obj (fixedDouble.obj s.both)).Obj :=
  (t.forgetMap.app ((doubleFunctor h Y .spaced).obj s.both)).obj d

end ComposablePair

/-- The quarter diagram. -/
structure Factorization (s : ComposablePair h Y P) where
  v : FixedDiagrams h Y
  inner : v ⟶ (fixedCospan s.leftColor).tgt
  outer : v ⟶ (fixedCospan s.rightColor).src
  cuts : Cuts inner outer

  close : fixedDouble.obj s.both ⟶ v
  open_ : (fixedCospan s.rightColor).src ⟶ v
  pack : v ⟶ (fixedCospan s.compositeColor).tgt
  active_close : Active close
  active_open : Active open_
  active_pack : Active pack

  discard : (fixedCospan s.rightColor).src ⟶ (fixedCospan s.leftColor).base
  discard_cuts : Cuts discard (𝟙 _)

  pack_close : close ≫ pack = fixedDouble.map s.join ≫ (fixedCospan s.compositeColor).arrow
  pack_open : open_ ≫ pack = (fixedCospan s.rightColor).arrow
  inner_close : close ≫ inner = fixedDouble.map s.fst ≫ (fixedCospan s.leftColor).arrow
  outer_close : close ≫ outer = fixedDouble.map s.snd
  inner_open : open_ ≫ inner = discard ≫ (fixedCospan s.leftColor).pointMap
  outer_open : open_ ≫ outer = 𝟙 _

open SpatialAlgebra CupCap
variable [CylinderReparam.IntervalOperations] {F : GlobalDiagram h} {r : Mirror F}
  (t : ComparisonSpan (framedDiagram Y F)) (e : CupSystem r)

def RealizesCup (a : MirrorComparison.Color h Y P) (d : ((singletonTest a).evalDiagram t.B).src.Obj)
    (m : ((singletonTest a).evalDiagram t.B).PointedHom d) : Prop :=
  MirrorPair a t.main d ∧ RepresentsCup a t.main d e m

/-- `PointedHom` comparison over unaries. -/
def PreservesCups {a : MirrorComparison.Color h Y P} {b : MirrorComparison.Color h Y R}
    {f : MirrorComparison.singleton a ⟶ MirrorComparison.singleton b} (hf : Active f)
      (u : CospanTransport f) : Prop :=
  ∀ d m n, RealizesCup t e a d m → RealizesCup t e b (mapDouble t hf d) n →
    HEq ((u.toMap.evalDiagram (fixedDiagram t.E)).send rfl (output t a d m))
      (output t b (mapDouble t hf d) n)

def Balanced {s : ComposablePair h Y P} (q : Factorization s) : Prop :=
  ∀ (d : s.Input t),
    let da := s.first t d
    let db := s.second t d
    let dc := s.compositeObj t d
    let Q := fixedDiagram t.E
    let b := eraseObj t s.rightColor db
    let c := eraseObj t s.compositeColor dc
    ∀ ma mb mc, RealizesCup t e s.leftColor da ma → RealizesCup t e s.rightColor db mb →
      RealizesCup t e s.compositeColor dc mc →
    ∃ (g : GrassmannHomH (Q.obj q.v)
        ((Q.map q.active_open).obj b) ((Q.map q.active_close).obj (s.composed t d)))
      (r : GrassmannHomH (targetCospan t s.compositeColor).tgt
        ((targetCospan t s.rightColor).arrow.obj b) ((targetCospan t s.compositeColor).arrow.obj c)),

      HEq (GrassmannH.via (Q.split q.cuts) g)
        (GrassmannH.pair (output t s.leftColor da ma) (GrassmannH.ident (targetCospan t s.rightColor).src b)) ∧
      HEq (GrassmannH.via (Q.map q.active_pack) g) r ∧
      output t s.compositeColor dc mc = r ⋄ₕ output t s.rightColor db mb

section
omit [CylinderReparam.IntervalOperations]

abbrev takeParamChange (a : MirrorComparison.Color h Y P) (r : R ⟶ P) :
    MirrorComparison.singleton a ⟶ MirrorComparison.singleton (IndexedBoundary.carry r.op a) :=
  Grothendieck.lift (ReflectedComposition.shift h Y .spaced) r.op _

lemma active_paramChange (a : MirrorComparison.Color h Y P) (r : R ⟶ P) :
    Active (takeParamChange a r) :=
  fun i => ⟨_, slotMap_id (x := ((ReflectedComposition.shift h Y .spaced).act r.op).obj
        (MirrorComparison.singleton a).fiber) i⟩

end

def Unital (i : I) (p : EndpointFamily h (Y i) P) : Prop :=
  let a := boundaryColor Y i (.unit p)
  fixedDouble.map (unitArrow Y i p) ≫ (fixedCospan a).arrow = (fixedCospan a).pointMap ∧
  ∀ d m,
    let x := (t.B.map ((doubleFunctor_preservesSlots h Y .spaced).active (unitArrow_a Y i p))).obj d
    RealizesCup t e a x m →
    HEq (output t a x m) (GrassmannH.ident (targetCospan t a).tgt (targetCospan t a).basepoint)

structure CupLaws : Prop where
  paramChange {P R : Topology.Prism} (a : MirrorComparison.Color h Y P) (r : R ⟶ P) :
    ∃ u : CospanTransport (takeParamChange a r), PreservesCups t e (active_paramChange a r) u ∧
      DGCat.QuasiFullyFaithful ((fixedDiagram t.E).map u.tgt_active)
  unitDecoration {P : Topology.Prism} (i : I) (p : EndpointFamily h (Y i) P) : Unital t e i p
  horizontal {P : Topology.Prism} (i j : I) (a : BoundaryPrism h (Y i) P) (s : PlacementPrism P (Y i) (Y j)) :
    ∃ u : CospanTransport (a := boundaryColor Y i a) (b := boundaryColor Y j (s.boundaryPrism a))
      (includeFiber.map (Generation.horizontal Y i j a s)),
      PreservesCups t e (singletonS.active (Generation.active_horizontal Y i j a s)) u
  reanchor {P : Topology.Prism} (i : I) {a b : BoundaryPrism h (Y i) P} (w : PhaseAdjustment a b 0) :
    ∃ u : CospanTransport (a := boundaryColor Y i a) (b := boundaryColor Y i b) (includeFiber.map (Generation.phaseAdjustment Y i w)),
      PreservesCups t e (singletonS.active (Generation.active_phaseAdjustment Y i w)) u
  stack {P : Topology.Prism} (s : ComposablePair h Y P) :
    ∃ q : Factorization s, Balanced t e q

end

end OAI.Geometry.Skein.ReflectedComposition

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}

section
variable {x y z : BoundaryIndex h Y m}

/-- A rectangle path. -/
abbrev Window (x y : BoundaryIndex h Y m) (i : Pos x) (j : Pos y) :=
  RectPrism y.base.unop (Y (input x i)) (Y (input y j))

def UsesRect (f : x ⟶ y) (i : Pos x) (j : Pos y) (d : Window x y i j) :=
  Passes f i j ⟨_, input x i, input y j, d⟩

lemma UsesRect.wire {f : x ⟶ y} {i j d} (h : UsesRect f i j d) :
    slotMap f i = some j :=
  Passes.wire h

lemma UsesRect.mem (f : x ⟶ y) (i j d) :
    UsesRect f i j d ↔ ⟨i, d⟩ ∈ (word f j).tiles :=
  rectLabel_mem i d

lemma UsesRect.comp {f : x ⟶ y} {g : y ⟶ z} {i j k d e}
    (l : UsesRect f i j d) (r : UsesRect g j k e) :
    UsesRect (f ≫ g) i k ((d.pull g.base.unop).seq e) := by
  apply (rectLabel_sub (a := input y) (fun j => ((word f j).pull g.base.unop).tiles) i _).mpr
  exact ⟨j, d.pull g.base.unop, e, (UsesRect.mem ..).mp r,
    List.mem_map_of_mem ((UsesRect.mem ..).mp l), rfl⟩

lemma passes_post {p : y ⟶ z} (hp : Projects p)
    (f : x ⟶ y) {j k} (w : slotMap p j = some k) {i τ} :
    Passes (f ≫ p) i k τ ↔ Passes f i j τ := by
  have u := HasProjections.proj_inert hp k
  have h := (verticalPlain_proj hp).identityPlacement k
  cases hp
  rename_i b s t p hp
  refine (rectLabel_sub_right (a := input (labelContext.obj s))
    (fun j => ((word f j).pull (𝟙 _)).tiles) h i τ).trans ?_
  simp only [Composition.pull_id]
  constructor
  · rintro ⟨j', wj, t⟩
    rw [u.unique w ((wire_word ..).mpr wj)]
    exact t
  · exact fun t => ⟨j, (wire_word ..).mp w, t⟩

lemma ZeroLog.detect_cuts {v : BoundaryIndex h Y m} {p : y ⟶ z} {q : y ⟶ v}
    (c : Cuts p q) {f : x ⟶ y} (l : ZeroLog (f ≫ p)) (r : ZeroLog (f ≫ q)) :
    ZeroLog f := by
  intro j
  have h : ZeroLog (f ≫ slice y j) := by
    rcases cut_cover c j with i|i
    · obtain ⟨_, hp, w⟩ := unitDecoration_slice c.fst i
      rw [← w, ← Category.assoc]
      exact l.comp (verticalPlain_proj hp).zeroLog
    · obtain ⟨_, hp, w⟩ := unitDecoration_slice c.snd i
      rw [← w, ← Category.assoc]
      exact r.comp (verticalPlain_proj hp).zeroLog
  simpa only [word_comp_slice] using h (0 : Fin 1)

lemma ZeroLog.mirror {f : x ⟶ y} (h : ZeroLog f) :
    ZeroLog ((reflectBoundaries _ _ _).map f) := by
  intro j
  have := phaseData_reversal f j
  dsimp only [PhaseDataRectLabel.rev, ReflectedComposition.phaseData] at this
  rw [h, map_zero] at this
  injection this

lemma ZeroLog.double {f : x ⟶ y} (h : ZeroLog f) :
    ZeroLog ((doubleFunctor _ _ _).map f) := by
  apply ZeroLog.detect_cuts (sides y)
  · rw [positiveProjection.naturality]
    exact (verticalPlain_proj (sides x).fst).zeroLog.comp h
  · rw [negativeProjection.naturality]
    exact (verticalPlain_proj (sides x).snd).zeroLog.comp h.mirror

lemma Passes.pos {f : x ⟶ y} {i j τ}
    (h : Passes f i j τ) :
    Passes ((doubleFunctor _ _ _).map f) (secondHalf i) (secondHalf j) τ := by
  rw [← passes_post (sides y).fst _ (wire_projectOriginal (i := j) |>.mpr rfl),
      positiveProjection.naturality]
  exact ((verticalPlain_proj (sides x).fst).toTrivialGeometry.transfer f
      (wire_projectOriginal.mpr rfl) j τ).mpr h

lemma Passes.neg {f : x ⟶ y} {i j τ}
    (h : Passes f i j τ) :
    Passes ((doubleFunctor _ _ _).map f) (firstHalf i.rev) (firstHalf j.rev) τ.rev := by
  rw [← passes_post (sides y).snd _ (wire_projectReversed (i := j.rev) |>.mpr rfl),
      negativeProjection.naturality,
    (verticalPlain_proj (sides x).snd).toTrivialGeometry.transfer _ (wire_projectReversed.mpr rfl), passes_reversal,
    Fin.rev_rev, Fin.rev_rev, RectLabel.rev_rev]
  exact h

lemma usesRect_ext {f g : x ⟶ y} (b : f.base = g.base)
    (df : ZeroLog f) (dg : ZeroLog g)
    (eq : ∀ i, ∃ j d, UsesRect f i j d ∧ UsesRect g i j d) :
    f = g := by
  apply passes_ext b _ (fun j => by rw [df.phaseData, dg.phaseData])
  intro i j τ
  obtain ⟨k, d, l, r⟩ := eq i
  constructor
  · intro h
    cases Option.some.inj (l.wire.symm.trans h.wire)
    rw [h.unique l]; exact r
  · intro h
    cases Option.some.inj (r.wire.symm.trans h.wire)
    rw [h.unique r]; exact l

end

section
variable {x y : SpacedBoundaries h Y}

lemma ZeroLog.forgetHeights {f : x ⟶ y} (h : ZeroLog f) :
    ZeroLog ((eraseSpacing _ _).map f) := by
  intro j; change endValue (word f j).phaseLog = 0
  rw [h, map_zero]

lemma UsesRect.forgetHeights {f : x ⟶ y} {i j d}
    (h : UsesRect f i j d) :
    UsesRect ((eraseSpacing _ _).map f) i j d.erase := by
  rw [UsesRect.mem] at *
  exact List.mem_map_of_mem h

end

open MirrorComparison CylinderReparam
variable {P R : Topology.Prism}

structure OrderedHeights (P : Topology.Prism) where
  fst : CouponArray.Height P
  snd : CouponArray.Height P
  away : CouponArray.away fst snd

namespace OrderedHeights

variable (g : OrderedHeights P)

def heights := couple g.fst g.snd

abbrev atPt (p : P) : OrderedPair := ⟨_, _, g.away p⟩

lemma orderedPair_piecewiseSmooth : CupCap.CupSystem.OrderedPairPiecewiseSmooth g.atPt :=
  ⟨g.fst.pp, g.snd.pp⟩

def const (P : Topology.Prism) (g : OrderedPair) : OrderedHeights P :=
  ⟨.stationary _ g.l, .stationary _ g.r, fun _ => g.le⟩

def pull (q : R ⟶ P) : OrderedHeights R :=
  ⟨g.fst.pull q, g.snd.pull q, fun p => g.away (q p)⟩

variable (a : Color h Y P)

lemma stack : StackFamily (couple a.x.rev a.x) (.unit a.x.tgt) [0, 1] g.heights :=
  ⟨by decide, by decide, by simpa [heights, couple] using g.away, rfl, rfl, rfl⟩

def cospan : PointedCospan (SpacedBoundaries h Y) :=
  { singletonTest a with
    arrow := includeFiber.map (Generation.arrow (t := (g.stack a).term) rfl)
    active := by apply singletonS.active; apply Generation.UsesAll.active }

abbrev half (P : Topology.Prism) := const P .half

lemma zeroLog : ZeroLog (g.cospan a).arrow := fun _ => rfl

lemma usesRect (i : Fin 2) :
    UsesRect (g.cospan a).arrow i (0 : Fin 1) ⟨.refl .., g.heights i⟩ := by
  rw [UsesRect.mem]
  fin_cases i
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

end OrderedHeights

lemma zeroLog_unitOp (a : Color h Y P) : ZeroLog (singletonTest a).pointMap := fun _ => rfl

lemma unitOp_post {a : Color h Y P} {b : Color h Y R}
    (r : (singletonTest a).tgt ⟶ (singletonTest b).tgt) (d : ZeroLog r)
    (u : (singletonTest a).base ⟶ (singletonTest b).base) (h : u.base = r.base) :
    (singletonTest a).pointMap ≫ r = u ≫ (singletonTest b).pointMap :=
  usesRect_ext h.symm ((zeroLog_unitOp a).comp d)
    ((show ZeroLog u from fun j => Fin.elim0 j).comp (zeroLog_unitOp b))
    (fun i => Fin.elim0 i)

lemma ZeroLog.fixed {x y : FixedDiagrams h Y} {f : x.val ⟶ y.val}
    (d : ZeroLog f) (h : ∀ (i : Pos x.val) (j : Pos y.val) (τ : RectLabel Y),
      Passes f i j τ → Passes f i.rev j.rev τ) :
    eqToHom x.fixed ≫ f = (reflectBoundaries _ _ _).map f ≫ eqToHom y.fixed := by
  rw [fixed_iff]
  constructor
  · intro i j τ
    constructor
    · intro w
      have := h _ _ _ w
      rwa [Fin.rev_rev, Fin.rev_rev, ← w.rev_rectLabel, RectLabel.rev_rev] at this
    · intro w; rw [w.rev_rectLabel]; exact h _ _ _ w
  intro j; rw [d.phaseData, d.phaseData, index_rev]
  exact congrArg (PhaseDataRectLabel.mk _ _) (map_zero reverseLog)

/-! ## Basic unaries -/

variable {a : Color h Y P} {b : Color h Y R}
local notation "o" => (0 : Fin 1)

structure CompatibleTransport (f : MirrorComparison.singleton a ⟶
      MirrorComparison.singleton b) where
  cup : MirrorComparison.singleton (doubledColor a) ⟶ MirrorComparison.singleton (doubledColor b)
  base : f.base = cup.base
  zeroLog : ZeroLog f
  cup_zeroLog : ZeroLog cup
  route : PlacementPrism R (Y a.i) (Y b.i)
  usesRect : UsesRect f o o ⟨route, 1⟩
  cup_usesRect : UsesRect cup o o ⟨route, 1⟩

namespace CompatibleTransport
variable {f : MirrorComparison.singleton a ⟶ MirrorComparison.singleton b}
  (l : CompatibleTransport f)
include l

lemma active : Active f := by
  intro i; cases Subsingleton.elim (α := Fin 1) i o
  exact ⟨_, l.usesRect.wire⟩

lemma cup_active : Active l.cup := by
  intro i; cases Subsingleton.elim (α := Fin 1) i o
  exact ⟨_, l.cup_usesRect.wire⟩

lemma source_usesRect (i : Fin 2) :
    UsesRect ((doubleFunctor _ _ _).map f) i i ⟨l.route, 1⟩ := by
  fin_cases i
  · rw [← flipHeight_one]
    exact Passes.neg l.usesRect
  · exact Passes.pos l.usesRect

variable (g : OrderedHeights P) (g' : OrderedHeights R) (he : g.pull f.base.unop = g')
include he

lemma stack :
    (g.cospan a).arrow ≫ l.cup = (doubleFunctor h Y .spaced).map f ≫ (g'.cospan b).arrow := by
  refine usesRect_ext l.base.symm ((g.zeroLog a).comp l.cup_zeroLog)
    (l.zeroLog.double.comp (g'.zeroLog b)) ?_
  intro i
  refine ⟨o, _, (g.usesRect a i).comp l.cup_usesRect, ?_⟩
  refine Eq.mpr (congrArg (UsesRect _ _ _) ?_) ((l.source_usesRect i).comp (g'.usesRect b i))
  refine RectPrism.ext rfl ?_
  change 1 * ((g.heights i).pull _) = _ * 1
  rw [one_mul, mul_one, ← l.base, ← he]
  change _ = (g.pull _).heights i
  change Fin 2 at i; fin_cases i <;> rfl

omit he

def emptyMap : (singletonTest a).base ⟶ (singletonTest b).base :=
  (OrderedOperations.arrow (r := l.cup.base)
    ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun {j} => Fin.elim0 j⟩)

lemma unitOp : (singletonTest a).pointMap ≫ l.cup = l.emptyMap ≫ (singletonTest b).pointMap :=
  unitOp_post l.cup l.cup_zeroLog l.emptyMap rfl

def cospan : PointedCospan.Map (g.cospan a) (g'.cospan b) where
  src := (doubleFunctor _ _ _).map f
  tgt := l.cup
  base := l.emptyMap
  src_active := (doubleFunctor_preservesSlots _ _ _).active l.active
  tgt_active := l.cup_active
  arrow_comm := l.stack g g' he
  point_comm := l.unitOp

abbrev standard : PointedCospan.Map (singletonTest a) (singletonTest b) :=
  l.cospan (.half P) (.half R) rfl

def cospanTransport : CospanTransport f where
  src := fixedDouble.map f
  tgt := ⟨(eraseSpacing _ _).map l.cup, l.cup_zeroLog.forgetHeights.fixed (by
    intro i j; cases Subsingleton.elim (α := Fin 1) i o
    cases Subsingleton.elim (α := Fin 1) j o
    exact fun _ => id)⟩
  base := ⟨(eraseSpacing _ _).map l.emptyMap, ZeroLog.fixed (fun j => Fin.elim0 j) (fun i => Fin.elim0 i)⟩
  src_active := (fixedDoubleS h Y).active l.active
  tgt_active := (FixedSubcategory.active _).mpr ((eraseSpacingS _ _).active l.cup_active)
  arrow_comm := FixedSubcategory.Hom.ext (by
    change (eraseSpacing _ _).map (singletonTest a).arrow ≫ (eraseSpacing _ _).map l.cup =
      (fixedDouble.map f).val ≫ _
    rw [fixedDouble_map, ← Functor.map_comp,
        show (singletonTest a).arrow ≫ l.cup = _ from l.standard.arrow_comm, Functor.map_comp]
    rfl)
  point_comm := FixedSubcategory.Hom.ext ((Functor.map_comp (eraseSpacing _ _) (singletonTest a).pointMap l.cup).symm.trans
    ((congrArg (eraseSpacing _ _).map l.unitOp).trans ((eraseSpacing _ _).map_comp _ _)))
  source_eq := rfl

end CompatibleTransport

def compatibleTransportParamChange (a : Color h Y P) (q : R ⟶ P) :
    CompatibleTransport (takeParamChange a q) where
  cup := takeParamChange (doubledColor a) q
  base := rfl
  zeroLog _ := rfl
  cup_zeroLog _ := rfl
  route := .refl ..
  usesRect := (UsesRect.mem ..).mpr List.mem_cons_self
  cup_usesRect := (UsesRect.mem ..).mpr List.mem_cons_self

variable (Y)

def compatibleTransportHorizontal (i j : I) (a : BoundaryPrism h (Y i) P)
    (s : PlacementPrism P (Y i) (Y j)) :
    CompatibleTransport (a := boundaryColor Y i a) (b := boundaryColor Y j (s.boundaryPrism a))
      (includeFiber.map (Generation.horizontal Y i j a s)) where
  cup := includeFiber.map (Generation.horizontal Y i j (.unit a.tgt) s)
  base := rfl
  zeroLog _ := rfl
  cup_zeroLog _ := rfl
  route := s
  usesRect := (UsesRect.mem ..).mpr List.mem_cons_self
  cup_usesRect := (UsesRect.mem ..).mpr List.mem_cons_self

lemma phaseShift_target (i : I) {a b : BoundaryPrism h (Y i) P} (w : PhaseAdjustment a b 0) :
    PhaseAdjustment (.unit a.tgt) (.unit b.tgt) 0 :=
  .reanchor w.t w.t (funext fun _ =>
    (Boundary.phase_unit _).trans (Boundary.phase_unit _).symm)

def compatibleTransportPhaseShift (i : I) {a b : BoundaryPrism h (Y i) P}
    (w : PhaseAdjustment a b 0) :
    CompatibleTransport (a := boundaryColor Y i a) (b := boundaryColor Y i b)
      (includeFiber.map (Generation.phaseAdjustment Y i w)) where
  cup := includeFiber.map (Generation.phaseAdjustment Y i (phaseShift_target Y i w))
  base := rfl
  zeroLog _ := rfl
  cup_zeroLog _ := rfl
  route := .refl ..
  usesRect := (UsesRect.mem ..).mpr List.mem_cons_self
  cup_usesRect := (UsesRect.mem ..).mpr List.mem_cons_self

variable (i : I) (p : EndpointFamily h (Y i) P)

lemma unitArrow_double :
    (doubleFunctor h Y .spaced).map (unitArrow Y i p) ≫
      (singletonTest (boundaryColor Y i (.unit p))).arrow =
      unitArrow Y i p := by
  have d : ZeroLog (unitArrow Y i p) := fun _ => rfl
  exact usesRect_ext rfl (d.double.comp ((OrderedHeights.half P).zeroLog _)) d
    (fun i => Fin.elim0 i)

lemma unitArrow_fixedDouble :
    fixedDouble.map (unitArrow Y i p) ≫ (fixedCospan (boundaryColor Y i (.unit p))).arrow =
      (fixedCospan (boundaryColor Y i (.unit p))).pointMap := by
  apply FixedSubcategory.Hom.ext
  change (fixedDouble.map (unitArrow Y i p)).val ≫ (eraseSpacing _ _).map
    (singletonTest (boundaryColor Y i (.unit p))).arrow = _
  rw [fixedDouble_map, ← Functor.map_comp, unitArrow_double]
  rfl

end

end OAI.Geometry.Skein.ReflectedComposition
