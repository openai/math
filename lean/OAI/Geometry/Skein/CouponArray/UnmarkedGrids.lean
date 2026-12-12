import OAI.Geometry.Skein.CouponArray.CouponCriterion
import OAI.Geometry.Skein.CouponArray.FillingSlots
import OAI.Geometry.Skein.CouponArray.GridGenerators
import OAI.Geometry.Skein.CouponArray.LittleDiskIsotopies

/-!
Unmarked diagrams correspond to tangle grids after forgetting the substitution data.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

open _root_.OAI.Geometry.Skein.CouponArray (ArrayIdx Labels Cell TermArray BarFamily VertexLabel Layout)

variable {P Q : Topology.Prism} {a b : ArrayIdx} {K : Type} {c : SlotColors K}

lemma stars_ext {x y : Labels P a} (e : ∀ p, vertexLabels x p = vertexLabels y p) :
    x = y :=
  funext fun i => funext fun j => VertexLabel.ext_diskConfigAt
    (fun p => congrFun (congrFun (e p) i) j)

def labels {ν : K → BoundaryPair} (w : GridFamily ν P a) : Labels P a :=
  fun i j => VertexLabel.ofDiskConfig _ (w.vertexLabelIsPlot i j)

lemma vertexConfig_labels {ν : K → BoundaryPair} (w : GridFamily ν P a) (p : P) :
    (w.get p).vertexLabel = vertexLabels (labels w) p :=
  funext fun i => funext fun j => (VertexLabel.round _ (w.vertexLabelIsPlot i j) p).symm

lemma vertexConfig_tone {ν : K → BoundaryPair} {w : GridFamily ν P a} {p : P}
    {x : Labels P a} (s : (w.get p).vertexLabel = vertexLabels x p) (i) :
    ((w.get p).labeledDiagram i).boundaryPair = Boundary.boundaryPair (boundary (x.edge i) p) := by
  rw [DiagramData.boundaryPair, (w.get p).bot, (w.get p).top, s]
  rfl

abbrev substitution (x : TermArray c.colors P a) (i) :
    Substitution (c.constantColors P) (boundaries x.layout i) :=
  x.operation i

abbrev DistinctGrid (c : SlotColors K) (P : Topology.Prism) (a : ArrayIdx) :=
  (gridDiagram c.boundaryPairs).distinct.atP P a

abbrev forgetDistinct (w : DistinctGrid c P a) : GridFamily c.boundaryPairs P a := w.val

structure RealizesGrid (w : GridFamily c.boundaryPairs P a) (x : TermArray c.colors P a) :
    Prop where
  vertexConfig (p) : (w.get p).vertexLabel = vertexLabels x.layout.frame p
  realizes (p i) : Realizes ((w.get p).labeledDiagram i) (substitution x i) p

namespace RealizesGrid

variable {w : GridFamily c.boundaryPairs P a} {x : TermArray c.colors P a}

lemma pull (s : RealizesGrid w x) (r : Q ⟶ P) : RealizesGrid (w.pull r) (x.pull r) :=
  ⟨fun _ => s.vertexConfig _, fun _ i => (s.realizes _ i).pull (r := r)⟩

lemma left {v : GridFamily c.boundaryPairs P a} (s : RealizesGrid w x) (t : RealizesGrid v x) :
    w = v := by
  apply GridFamily.eq
  intro p
  have k := (s.vertexConfig p).trans (t.vertexConfig p).symm
  refine LabeledGrid.ext k (funext fun i => (s.realizes p i).left (t.realizes p i) ?_ ?_)
  · rw [(w.get p).bot, (v.get p).bot, k]
  · rw [(w.get p).top, (v.get p).top, k]

lemma right {y : TermArray c.colors P a} (s : RealizesGrid w x) (t : RealizesGrid w y) :
    x = y := by
  have e := Layout.ext (stars_ext (fun p => (s.vertexConfig p).symm.trans (t.vertexConfig p)))
  cases x; cases y; cases e
  exact TermArray.ext _ _ rfl (funext fun i =>
    Realizes.right (fun p => s.realizes p i) (fun p => t.realizes p i))

lemma charge [Finite K] (s : RealizesGrid w x) :
    TermArray.charge x = (gridDiagram c.boundaryPairs).charge w := by
  funext i
  rw [charge_get w i P.point]
  exact ((Charge.ofSet_nodup _).ext (s.realizes P.point i).fresh).mpr
    fun j => (Charge.mem_ofSet ..).trans ((s.realizes P.point i).mem j).symm

lemma collared [Finite K] (s : RealizesGrid w x) (i) : GridResolution.Collared (substitution x i) :=
  Realizes.collared (w.labeledDiagramIsPlot i) (fun p => s.realizes p i)

theorem of_fresh [Finite K] (w : DistinctGrid c P a) : ∃ x, RealizesGrid (forgetDistinct w) x := by
  let x := labels (forgetDistinct w)
  have fresh : ((gridDiagram c.boundaryPairs).total (forgetDistinct w)).Nodup := w.prop
  have fd (i p) : (((forgetDistinct w).get p).labeledDiagram i).labels.Nodup := by
    rw [← charge_get]
    exact Charge.nodup_le fresh ((gridDiagram c.boundaryPairs).charge_le_total ..)
  choose f z l using fun i => exists_realization ((forgetDistinct w).labeledDiagramIsPlot i)
    (fd i) (x.edge i) (fun p => vertexConfig_tone (vertexConfig_labels (forgetDistinct w) p) i)
  let u : Layout P a := {
    frame := x
    feasible := f
    pp _ := LabelPair.pp _
  }
  have mem (i k) : k ∈ (gridDiagram c.boundaryPairs).charge (forgetDistinct w) i ↔ k ∈ (z i).used :=
    (l i P.point).mem k
  exact ⟨⟨u, z, @fun _ _ _ t s => Charge.right fresh
    ((mem _ _).mpr t) ((mem _ _).mpr s)⟩,
    vertexConfig_labels (forgetDistinct w), fun p i => l i p⟩

theorem of_collared [Finite K] (h : ∀ i, GridResolution.Collared (substitution x i)) :
    ∃ w : DistinctGrid c P a, RealizesGrid (forgetDistinct w) x := by
  choose v t using fun i => (h i).realizes
  let w : GridFamily c.boundaryPairs P a := {
    get p := {
      vertexLabel := vertexLabels x.layout.frame p
      labeledDiagram i := v i p
      bot i := congrArg Prod.fst ((t i).2.1 p)
      top i := congrArg Prod.snd ((t i).2.1 p)
    }
    piece := LabeledGrid.valid_iff.mpr ⟨fun i j => (x.layout.frame i j).valid, fun i => (t i).1⟩
  }
  have s : RealizesGrid w x := ⟨fun _ => rfl, fun p i => (t i).2.2 p⟩
  refine ⟨⟨w, ?_⟩, s⟩
  change (∑ i, (gridDiagram c.boundaryPairs).charge w i).Nodup
  rw [← s.charge]
  exact x.nodup _

end RealizesGrid

private abbrev inducedSubstitution (x : TermArray c.colors P a) (f : BarFamily P a b) :=
  GridAction.substitution hasTangleFamilies
    (show gridLayouts.Acts f x.layout (x.act gridOperations f).layout from rfl)

lemma zone_mapBar (x : TermArray c.colors P a) (f : BarFamily P a b) (p : P) {i j}
    (h : f.hit i j) {k} (u : k ∈ (substitution x i).used) :
    (substitution (x.act gridOperations f) j).zone p (i := k) ⟨⟨i, h⟩, u⟩ =
      (f.eval p).rectangles i * (substitution x i).zone p u :=
  (Substitution.zone_join (inducedSubstitution x f j) (substitution x) x.disjointUses p h u).trans
    (congrArg (· * _) (GridAction.zone _ _ j p h))

lemma render_mapBar (x : TermArray c.colors P a) (f : BarFamily P a b) (p : P) (j : Cell b) (u) :
    (substitution (x.act gridOperations f) j).applyTangles p u =
      CellTangles.push (show f.cast x.layout.frame = (x.act gridOperations f).layout.frame from rfl)
        p (fun i => (substitution x i).applyTangles p u) j :=
  (Substitution.applyTangles_join (inducedSubstitution x f j) (substitution x) x.disjointUses p
      u).trans
    (GridAction.render ..)

lemma RealizesGrid.mapBar {w : GridFamily c.boundaryPairs P a} {x : TermArray c.colors P a}
    (s : RealizesGrid w x) (f : BarFamily P a b) :
    RealizesGrid (w.mapBar f) (x.act gridOperations f) := by
  constructor
  · intro p
    exact (congrArg (f.eval p).starCast (s.vertexConfig p)).trans (vertexLabels_cast ..).symm
  intro p j
  change Realizes (((w.get p).act (f.eval p)).labeledDiagram j) _ p
  constructor
  · intro k g t
    rw [LabeledGrid.act_slotsOfLabel] at t
    obtain ⟨i, h, g', a, rfl⟩ := t
    obtain ⟨u, e⟩ := (s.realizes p i).labels a
    refine ⟨⟨⟨i, h⟩, u⟩, ?_⟩
    rw [zone_mapBar x f p h u, ← e]
    rfl
  · rintro k ⟨⟨i, h⟩, u⟩
    obtain ⟨g, t⟩ := (s.realizes p i).all u
    rw [LabeledGrid.act_slotsOfLabel]
    exact ⟨_, i, h, g, t, rfl⟩
  · intro a y hy
    rw [render_mapBar]
    let v := tangleGrid x.layout.frame p (fun i => (substitution x i).applyTangles p a)
    change (((f.eval p).mapGrid (w.get p).diagramGrid).diagram j).wire y =
      (((f.eval p).mapGrid v).diagram j).wire y
    by_cases k : ∀ i, f.hit i j → y ∉ ((f.eval p).rectangles i).core
    · exact (f.eval p).mapGrid_wire_eq_off_cores (s.vertexConfig p) j k

    push Not at k
    obtain ⟨i, h, k⟩ := k
    have r := BoxPlacement.core_body _ k
    rw [(f.eval p).mapGrid_wire_of_mem_body _ h r, (f.eval p).mapGrid_wire_of_mem_body v h r, ProductScale.cancel]
    refine (s.realizes p i).off a _ (fun t u => ?_)
    have e := hy t ⟨⟨i, h⟩, u⟩
    rwa [zone_mapBar x f p h u, BoxPlacement.core_mul] at e

variable [Finite K]

def toSubstitutions (c : SlotColors K) :
    (gridDiagram c.boundaryPairs).distinct.toArraySystem ⟶ TermArray.arraySystem gridOperations
      c.colors where
  «on» w := (RealizesGrid.of_fresh w).choose
  pull _ w := (RealizesGrid.of_fresh _).choose_spec.right ((RealizesGrid.of_fresh w).choose_spec.pull _)
  act _ w := (RealizesGrid.of_fresh _).choose_spec.right ((RealizesGrid.of_fresh w).choose_spec.mapBar _)

lemma toSubstitutions_realizesGrid (w : DistinctGrid c P a) :
    RealizesGrid (forgetDistinct w) ((toSubstitutions c).on w) :=
  (RealizesGrid.of_fresh w).choose_spec

lemma toSubstitutions_inj : Injective (fun w : DistinctGrid c P a => (toSubstitutions c).on w) :=
  fun v w (e : (toSubstitutions c).on v = (toSubstitutions c).on w) => Subtype.ext
    ((toSubstitutions_realizesGrid v).left (e.symm ▸ toSubstitutions_realizesGrid w))

lemma toSubstitutions_range (x : TermArray c.colors P a) :
    x ∈ range (fun w => (toSubstitutions c).on w) ↔ ∀ i, GridResolution.Collared
      (substitution x i) := by
  constructor
  · rintro ⟨w, rfl⟩
    exact (toSubstitutions_realizesGrid w).collared
  · intro h
    obtain ⟨w, s⟩ := RealizesGrid.of_collared h
    exact ⟨w, (toSubstitutions_realizesGrid w).right s⟩

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

open _root_.OAI.Geometry.Skein.CouponArray (ArrayIdx Cell BarFamily Layout ArraySystem LabeledLayout GridResolution)

def emptyColors : Empty → BoundaryPair := Empty.elim

variable {P : Topology.Prism} {a b : ArrayIdx}

namespace Unmarked

abbrev unmarkedGrids := (gridDiagram emptyColors).toArraySystem

def tangleFamily (x : LabeledLayout P a) (i : Cell a) : TangleFamily (x.layout.frame.edge i) :=
  TangleFamily.ofName (x.layout.feasible i) (x.cast i)

lemma tangleFamily_name (x : LabeledLayout P a) (i) :
    (tangleFamily x i).name (x.layout.feasible i) = x.cast i :=
  (TangleFamily.nameEquiv _).right_inv _

def cellTangles (x : LabeledLayout P a) (p : P) : CellTangles x.layout.frame p :=
  fun i => (tangleFamily x i).get p

def gridFamily (x : LabeledLayout P a) : GridFamily emptyColors P a where
  get p := {
    vertexLabel := vertexLabels x.layout.frame p
    labeledDiagram i := LabeledDiagram.bare emptyColors (cellTangles x p i).toWiredDiagram (cellTangles x p i).empty
    bot i := (cellTangles x p i).bot_eq
    top i := (cellTangles x p i).top_eq
  }
  piece := LabeledGrid.valid_iff.mpr ⟨fun i j => (x.layout.frame i j).valid, fun i =>
    tile_iff.mpr ⟨DiagramFamily.valid.mp (tangleFamily x i).isPlot, fun k => k.elim⟩⟩

lemma gridFamily_diagramGrid (x : LabeledLayout P a) (p : P) :
    ((gridFamily x).get p).diagramGrid = Diagram.tangleGrid x.layout.frame p (cellTangles x p) :=
      rfl

lemma gridFamily_inj : Injective (gridFamily (P := P) (a := a)) := by
  intro x y e
  have h : x.layout = y.layout :=
    Layout.ext (stars_ext fun p => congrArg (fun z => (z.get p).vertexLabel) e)
  cases x; cases y; cases h
  exact congrArg _ (funext fun i => (TangleFamily.nameEquiv _).symm.injective
    (TangleFamily.ext fun p => Tangle.ext (congrArg (fun z => ((z.get p).labeledDiagram i).toWiredDiagram) e)))

lemma patch_mapBar (x : LabeledLayout P a) (f : BarFamily P a b) (p : P) :
    cellTangles (gridOperations.actOnLayout f x) p =
      CellTangles.push (show f.cast x.layout.frame =
          (gridOperations.actOnLayout f x).layout.frame from rfl)
        p (cellTangles x p) := by
  funext j
  let e : gridLayouts.Acts f x.layout (gridOperations.actOnLayout f x).layout := rfl
  let z := GridAction.substitution hasTangleFamilies e j
  have h : z.applyFamily (tangleFamily x) = tangleFamily (gridOperations.actOnLayout f x) j := by
    unfold Substitution.applyFamily
    rw [show (fun i => (tangleFamily x i).name (boundaries x.layout i).feasible) = _ from
      funext (tangleFamily_name x)]
    rfl
  change (tangleFamily _ _).get p = _
  rw [← h, Substitution.applyFamily_get]
  exact GridAction.render hasTangleFamilies e j p _

lemma menu_ext {x y : LabeledGrid emptyColors a} (e : x.diagramGrid = y.diagramGrid) :
    x = y :=
  LabeledGrid.same e (fun _ => funext fun k => k.elim)

lemma gridFamily_mapBar (x : LabeledLayout P a) (f : BarFamily P a b) :
    gridFamily (gridOperations.labeledLayouts.act f x) = (gridFamily x).mapBar f := by
  refine GridFamily.eq fun p => menu_ext ?_
  change ((gridFamily (gridOperations.actOnLayout f x)).get p).diagramGrid =
    (((gridFamily x).get p).act (f.eval p)).diagramGrid
  rw [LabeledGrid.act_diagramGrid, gridFamily_diagramGrid, gridFamily_diagramGrid, patch_mapBar,
      CellTangles.tangleGrid_push]

variable (w : GridFamily emptyColors P a)

lemma outsideSlots (p : P) (i) : ((w.get p).labeledDiagram i).slots = ∅ := by
  ext
  rw [LabeledDiagram.mem_slots_iff]
  simp

def familyOfGrid (i : Cell a) : TangleFamily ((labels w).edge i) where
  get p := ⟨_, congrArg Prod.fst (vertexConfig_tone (vertexConfig_labels w p) i),
    congrArg Prod.snd (vertexConfig_tone (vertexConfig_labels w p) i), outsideSlots w p i⟩
  isPlot := DiagramFamily.valid.mpr (tile_iff.mp (w.labeledDiagramIsPlot i)).1

def toTangles : LabeledLayout P a where
  layout := ⟨labels w, fun i => (familyOfGrid w i).feasible, fun _ => LabelPair.pp _⟩
  cast i := (familyOfGrid w i).name _

lemma familyOfGrid_eq (i) : tangleFamily (toTangles w) i = familyOfGrid w i :=
  (TangleFamily.nameEquiv _).left_inv _

lemma gridFamily_toTangles : gridFamily (toTangles w) = w :=
  GridFamily.eq fun p => menu_ext (DiagramGrid.ext (vertexConfig_labels w p).symm (funext fun i =>
    congrArg (fun z => (z.get p).toWiredDiagram) (familyOfGrid_eq w i)))

def ofTangles : gridOperations.labeledLayouts ⟶ unmarkedGrids where
  «on» := gridFamily
  pull _ _ := rfl
  act f x := gridFamily_mapBar x f

def forgetGrid : unmarkedGrids ⟶ gridOperations.labeledLayouts where
  «on» := toTangles
  pull r x := gridFamily_inj ((gridFamily_toTangles _).trans
    (congrArg (unmarkedGrids.pull r) (gridFamily_toTangles x).symm))
  act f x := gridFamily_inj ((gridFamily_toTangles _).trans
    ((congrArg (unmarkedGrids.act f) (gridFamily_toTangles x).symm).trans (gridFamily_mapBar _ f).symm))

open _root_.CategoryTheory.Functor

def tangleGrid (g : CouponArray.GridResolution unmarkedGrids) :
    CouponArray.GridResolution gridOperations.labeledLayouts where
  F := g.F
  aug := g.aug ≫ (CategoryTheory.Functor.const _).map forgetGrid
  form := g.form
  resolves i :=
    haveI : IsIso ((ArraySystem.nat forgetGrid).app i) := by
      refine ⟨(ArraySystem.nat ofTangles).app i, ?_, ?_⟩
      · exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _
          (fun x => gridFamily_toTangles x))
      · exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _
          (fun x => gridFamily_inj (gridFamily_toTangles (gridFamily x))))
    (g.resolves i).comp (CategoryTheory.DG.WeakEq.iso ((ArraySystem.nat forgetGrid).app i))

end Unmarked

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
