import OAI.Geometry.Skein.CouponArray.GridRefinements
import OAI.Geometry.Skein.CouponArray.StripDecomposition

/-!
A common refinement near each cut gives a criterion for resolving a grid.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

variable {K : Type}

def compatibleGrids (atomic : Prop) (ν : K → BoundaryPair) :
    GridCompatibility GridPartition.orderedGrids (gridDiagram ν).toArraySystem where
  test := AdmissibleGrid atomic
  test_pull r _ _ k := k.pull r
  test_mapBar {P a b} f x d k := by
    let r : BarFamily P a (a.1, b.2) := .rows _ a.1 f.vertical
    let c : BarFamily P (a.1, b.2) b := .columns _ f.horizontal b.2
    have e : r.seq c = f := Bar.ext (HorizontalBar.id_seq _) (VerticalBar.seq_id _)
    rw [← e, ← ArraySystem.act_act, ← ArraySystem.act_act]
    exact Columns.admissibleGrid f.horizontal (Rows.admissibleGrid f.vertical k)
  inj s := by
    cases s with
    | rows g h => exact Rows.inj g h
    | cols g h => exact Columns.inj g h
  reflect s := by
    cases s with
    | rows g h => exact fun k => Rows.reflect g h k
    | cols g h => exact fun k => Columns.reflect g h k
  vertical _ f _ _ _ k := Rows.split f k
  horizontal g f _ _ p k := Columns.split g f p k

def Resolves (atomic : Prop) (ν : K → BoundaryPair) :=
  ∀ a, ((compatibleGrids atomic ν).refinementSystem a).Resolves

variable {ν : K → BoundaryPair} {atomic : Prop}

def Resolves.grid (R : Resolves atomic ν) :
    CouponArray.GridResolution (gridDiagram ν).toArraySystem :=
  (compatibleGrids atomic ν).grid R

def Resolves.generatorGrid (R : Resolves False ν) : CouponGrid (generators ν) where
  toGridResolution := R.grid
  singleCoupon _ x _ := GeneratorSlot.easy (x.valid 0)
  split _ g _ _ h _ := GeneratorSlot.split g (Rows.inj g h)
  generatingRow_of_singleCoupon _ x _ := GeneratorSlot.isWhole_of_singleCoupon (x.valid 0)
  contract c i t :=
    (compatibleGrids False ν).contract _ _ (GeneratorSlot.whole c i t) (fun d _ => GridPartition.whole_refinedBy d)

lemma Resolves.hasInjectiveProjection (R : Resolves True ν)
    {P : Topology.Prism} (k : SimplexCategoryᵒᵖ)
    (x : (R.grid.F.obj k).atP P (1, 1))
    (hgen : (R.grid.form k).GeneratingRow x) (p : P) :
    let v := cellDiagram ((R.grid.aug.app k).on x) (0, 0)
    HasInjectiveProjection (v p).wire (1 : LittleDisk Diagram.Plane).closedBall
      (1 : LittleDisk ℝ).closedBall := by
  intro v
  have test : AdmissibleGrid True ((R.grid.aug.app k).on x) (x.tag 0) := x.valid 0
  rw [show x.tag 0 = GridPartition.whole _ _ from hgen] at test
  have s :
      SlabCover True (v p).toDiagramData (1 : LittleDisk ℝ).closedBall
        ((DisjointPlacements.singleton ()).disksAt p) :=
    (test 0 0).coversSlabs p ⟨1, ColumnPackings.whole _ _⟩ rfl
  exact s.hasInjectiveProjection trivial 1 (by rw [DisjointPlacements.singleton_disksAt]; rfl)

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

open OAI.Topology.Prism
open Opposite

variable {P Q : Topology.Prism} {m : ℕ}

structure MarkedSubdivision (P : Topology.Prism) (m : ℕ) where
  slabPartition : SlabPartition P m
  cuts : Set ℝ

def MarkedSubdivision.pull (s : MarkedSubdivision P m) (r : Q ⟶ P) : MarkedSubdivision Q m :=
  ⟨SlabPartition.pull r s.slabPartition, s.cuts⟩

abbrev SlabPartition.refinedBy : SlabPartition P m → SlabPartition P m → Prop :=
  DisjointPlacements.RefinedBy ColumnPackings.refinedBy

def MarkedSubdivision.refinedBy (s t : MarkedSubdivision P m) :=
  SlabPartition.refinedBy s.slabPartition t.slabPartition

variable {K : Type} {a : ArrayIdx}

structure GridCriterion where
  base : DiagramData → Prop
  test {P : Topology.Prism} {m : ℕ} (i : Fin m) (v : P → DiagramData) (s : MarkedSubdivision P m) : Prop
  pull {P Q : Topology.Prism} (r : Q ⟶ P) {m} {i : Fin m} {v s} :
    test i v s → test i (v ∘ r) (s.pull r)

namespace GridCriterion
variable {ν : K → BoundaryPair}

abbrev MarkedGrid (P : Topology.Prism) (a : ArrayIdx) := Fin a.2 → MarkedSubdivision P a.1

def tags (a : ArrayIdx) : PrismPresheaf where
  obj P := MarkedGrid P.unop a
  map r := ↾fun d j => (d j).pull r.unop
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => funext fun _ =>
    congrArg (MarkedSubdivision.mk · _) (DisjointPlacements.map_id rfl ColumnPackings.pull_id _)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => funext fun _ =>
    congrArg (MarkedSubdivision.mk · _) (DisjointPlacements.map_comp _ _ _ _ rfl (ColumnPackings.pull_pull ..) _).symm

def gridPartition (d : MarkedGrid P a) : GridPartition P a := fun j => (d j).slabPartition

def Base (b : GridCriterion) (x : GridFamily ν P a) :=
  ∀ i p, b.base (cellData x i p)

def Test (b : GridCriterion) (x : GridFamily ν P a) (d : MarkedGrid P a) :=
  ∀ i : Cell a, b.test i.1 (cellData x i) (d i.2)

def admissibleFamilies (b : GridCriterion) (ν : K → BoundaryPair) (a : ArrayIdx) :
    PrismPresheaf where
  obj P := {x : GridFamily ν P.unop a // b.Base x}
  map r := ↾fun x => ⟨GridFamily.pull r.unop x.val, fun i p => x.property i (r.unop p)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def all (b : GridCriterion) (ν : K → BoundaryPair) (a : ArrayIdx) :
    RefinementSystem ((gridDiagram ν).piece a) (tags a) where
  rel d e := GridPartition.orderedGrids.rel (gridPartition d) (gridPartition e)
  refl _ := GridPartition.orderedGrids.refl _
  trans := GridPartition.orderedGrids.trans
  rel_pull r _ _ h := GridPartition.orderedGrids.rel_pull r h
  test := b.Test
  test_pull r _ _ h i := b.pull r (h i)

def refinementSystem (b : GridCriterion) (ν : K → BoundaryPair) (a : ArrayIdx) :
    RefinementSystem (b.admissibleFamilies ν a) (tags a) where
  rel := (b.all ν a).rel
  refl := (b.all ν a).refl
  trans := (b.all ν a).trans
  rel_pull := (b.all ν a).rel_pull
  test x := b.Test x.val
  test_pull r _ _ h i := b.pull r (h i)

def Resolves (b : GridCriterion) (ν : K → BoundaryPair) :=
  ∀ a, (b.refinementSystem ν a).Resolves

variable {b c : GridCriterion}

lemma all_resolves [Topology.PrismDescent.Descent] (univ : ∀ v, b.base v)
    (w : b.Resolves ν) (a) : (b.all ν a).Resolves := by
  let f : b.admissibleFamilies ν a ⟶ (gridDiagram ν).piece a := {
    app := fun _ => ↾Subtype.val
    naturality := fun _ _ _ => rfl }
  suffices h :
      RefinementSystem.DeformationComparison (b.refinementSystem ν a)
        (b.all ν a) f from h.iff_resolves.mp (w a)
  refine ⟨fun _ => Subtype.val_injective, fun e => e, Iff.rfl, ?_⟩
  intro n I _ P x l h
  have v (i) : (b.all ν a).Fits (GridFamily.pull (fst ..) (x i))
      (fun k => (tags a).map (fst (P i) Topology.Prism.interval).op (l i k)) :=
    fun k => (b.all ν a).test_pull _ (h i k)

  refine ⟨_, ?_, v, fun _ => rfl,
    fun i => ⟨⟨x i, fun _ _ => univ _⟩, rfl, h i⟩,
    fun i _ => ⟨⟨_, fun _ _ => univ _⟩, rfl, v i⟩⟩
  intro i j r e _
  exact congrArg (GridFamily.pull (fst ..)) e

lemma resolves [Topology.PrismDescent.Descent] {atomic : Prop} (w : b.Resolves ν)
    (univ : ∀ v, b.base v)
    (forward : ∀ {P : Topology.Prism} {m} {i : Fin m} {v : P → DiagramData} {s},
      b.test i v s → Admissible atomic v s.slabPartition i)
    (start : ∀ {P : Topology.Prism} {m} {i : Fin m} {v : P → DiagramData} {x},
      Admissible atomic v x i → b.test i v ⟨x,∅⟩) :
    GridResolution.Resolves atomic ν := by
  intro a
  let i : GridPartition.bars.piece a ⟶ tags a := {
    app := fun _ => ↾fun x j => ⟨x j,∅⟩
    naturality := fun _ _ _ => rfl }
  let r : tags a ⟶ GridPartition.bars.piece a := {
    app := fun _ => ↾gridPartition
    naturality := fun _ _ _ => rfl }
  exact RefinementSystem.retract (d := b.all ν a) i r (fun _ _ => rfl)
    ⟨fun e => e, fun h k => start (h k.1 k.2)⟩
    ⟨fun e => e, fun h u v => forward (h (u, v))⟩ (all_resolves univ w a)

structure TestFamily (ν : K → BoundaryPair) (m n : ℕ) where
  parameters : Topology.Prism
  diagrams : parameters → LabeledDiagram ν
  isPlot : (LabeledDiagram.plot ν).IsPlot diagrams
  col : Fin m
  subdivisions : Fin n → MarkedSubdivision parameters m

variable {n : ℕ}

def HoldsOn (b : GridCriterion) (p : TestFamily ν m n) :=
  (∀ q, b.base (diagramData p.diagrams q)) ∧ ∀ k, b.test p.col (diagramData p.diagrams)
    (p.subdivisions k)

structure Homotopy (p : TestFamily ν m n) where
  diagrams : p.parameters.prod Topology.Prism.interval → LabeledDiagram ν
  isPlot : (LabeledDiagram.plot ν).IsPlot diagrams
  start (q) : diagrams (onLeft _ 0 q) = p.diagrams q
  bot (z) : (diagrams z).bot = (p.diagrams (fst _ _ z)).bot
  top (z) : (diagrams z).top = (p.diagrams (fst _ _ z)).top

variable {p : TestFamily ν m n}

def Homotopy.path (r : Homotopy p) : TestFamily ν m n :=
  ⟨_, _, r.isPlot, p.col, fun k => (p.subdivisions k).pull (fst ..)⟩

def Homotopy.endpoint (r : Homotopy p) : TestFamily ν m n :=
  ⟨_, _, r.isPlot.reindex (piecewiseLinear (onLeft _ 1)), p.col, p.subdivisions⟩

structure Change (b c : GridCriterion) (ν : K → BoundaryPair) : Prop where
  base (v) : b.base v → c.base v
  test {P : Topology.Prism} {m : ℕ} (i : Fin m) (v : P → LabeledDiagram ν) (pp : (LabeledDiagram.plot ν).IsPlot v) (s) :
    (∀ p, b.base (diagramData v p)) → b.test i (diagramData v) s → c.test i (diagramData v) s

  exists_homotopies {m n : ℕ} {I : Type} [Finite I] (p : I → TestFamily ν m n)
      (h : ∀ i, c.HoldsOn (p i)) :
    ∃ r : ∀ i, Homotopy (p i),
      (∀ i, c.HoldsOn (r i).path) ∧
      (∀ i, b.HoldsOn (r i).endpoint) ∧
      (∀ i, b.HoldsOn (p i) → b.HoldsOn (r i).path) ∧
      ∀ i j x y (t : Topology.Prism.interval), (p i).diagrams x = (p j).diagrams y →
        (∀ k, ((p i).subdivisions k).cuts = ((p j).subdivisions k).cuts) →
        (r i).diagrams (pair x t) = (r j).diagrams (pair y t)

namespace Change

def inc (h : Change b c ν) (a) : b.admissibleFamilies ν a ⟶ c.admissibleFamilies ν a where
  app _ := ↾fun x => ⟨x.val, fun _ _ => h.base _ (x.property _ _)⟩
  naturality _ _ _ := rfl

variable (h : Change b c ν)

def sample (x : GridFamily ν P a) (l : Fin n → MarkedGrid P a)
    (i : Cell a) : TestFamily ν a.1 n :=
  ⟨_, _, track_valid x i, i.1, fun k => l k i.2⟩

lemma good (x : (c.admissibleFamilies ν a).obj (op P)) (l : Fin n → MarkedGrid P a) :
    RefinementSystem.Good (h.inc a) (b.refinementSystem ν a) x l ↔
      ∀ i, b.HoldsOn (sample x.val l i) :=
  ⟨by rintro ⟨y,rfl,k⟩ i; exact ⟨y.property i,fun j => k j i⟩,
   fun m => ⟨⟨x.val, fun i => (m i).1⟩, rfl, fun j i => (m i).2 j⟩⟩

def gridHomotopy {x : GridFamily ν P a} {l : Fin n → MarkedGrid P a}
    (r : ∀ i, Homotopy (sample x l i)) : GridFamily ν (P.prod Topology.Prism.interval) a :=
  assemble (fun i j => (GridFamily.pull (fst _ Topology.Prism.interval) x).vertexLabelIsPlot i j)
    (fun i => (r i).isPlot)
    (fun i _ => ((r i).bot _).trans (track_bot x i _))
    (fun i _ => ((r i).top _).trans (track_top x i _))

lemma simplifies (a) :
    RefinementSystem.DeformationComparison (b.refinementSystem ν a) (c.refinementSystem ν a)
      (h.inc a) := by
  refine ⟨?_, ?_, Iff.rfl, ?_⟩
  · intro P x y e
    have k := congrArg Subtype.val e
    exact Subtype.ext k
  · intro P x d k i
    exact h.test _ _ (track_valid x.val i) _ (x.property i) (k i)
  intro n I _ P x l a₀
  obtain ⟨r, path, stop, keep, same⟩ :=
    h.exists_homotopies (fun ij : I × Cell a => sample (x ij.1).val (l ij.1) ij.2)
      (fun ij => ⟨(x ij.1).property _, fun k => a₀ _ k ij.2⟩)

  let shot (i : I) := gridHomotopy (x := (x i).val) (l := l i) (fun j => r (i, j))
  refine ⟨fun i => ⟨shot i, fun j => (path (i, j)).1⟩,
    ?_, fun i k j => (path (i, j)).2 k, ?_, fun i => (good ..).mpr fun j => stop (i, j),
    fun i g => (good ..).mpr fun j => keep (i, j) ((h.good ..).mp g j)⟩
  · intro i j f e pins
    have eq : GridFamily.pull f (x j).val = (x i).val := congrArg Subtype.val e
    apply Subtype.ext
    change GridFamily.pull (OAI.Topology.Prism.prodMap f _) (shot j) = shot i
    apply film_ext
    · exact fun u v z => congrArg (fun s => vertexConfig s u v (fst _ _ z)) eq
    · intro d z
      let p := fst _ _ z
      let t := snd _ _ z
      exact same (j, d) (i, d) (f p) p t
        (congrArg (fun s => cellDiagram s d p) eq)
        (fun k => congrArg (fun l : MarkedGrid _ a => (l d.2).cuts) (pins k))
  · intro i
    apply Subtype.ext
    exact film_ext (fun _ _ _ => rfl) (fun d p => (r (i, d)).start p)

include h in
lemma resolves [Topology.PrismDescent.Descent] :
    b.Resolves ν ↔ c.Resolves ν :=
  forall_congr' fun a => (h.simplifies a).iff_resolves

end Change

end GridCriterion

structure PrismRestriction (P : Topology.Prism) where
  source : Topology.Prism
  arrow : source ⟶ P

def nearCuts (p : P) : Filter (PrismRestriction P) where
  sets := {V | ∃ U ∈ 𝓝 p, ∀ r : PrismRestriction P, range r.arrow ⊆ U → r ∈ V}
  univ_sets := ⟨univ, univ_mem, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨_, h, k⟩ sub => ⟨_, h, fun r e => sub (k r e)⟩
  inter_sets := fun ⟨_, h, k⟩ ⟨_, h', k'⟩ =>
    ⟨_, inter_mem h h', fun _ sub =>
      ⟨k _ (sub.trans inter_subset_left), k' _ (sub.trans inter_subset_right)⟩⟩

lemma nearCut {p : P} {f : P → Prop} (h : ∀ᶠ q in 𝓝 p, f q) :
    ∀ᶠ r in nearCuts p, ∀ q : r.source, f (r.arrow q) :=
  ⟨_, h, fun _ sub _ => sub (mem_range_self _)⟩

namespace GridCriterion

def HasCommonRefinements (b : GridCriterion) (ν : K → BoundaryPair) :=
  ∀ {m : ℕ} {P : Topology.Prism} (v : Fin m → P → LabeledDiagram ν),
    (∀ i, (LabeledDiagram.plot ν).IsPlot (v i)) →
    (∀ i p, b.base (diagramData (v i) p)) →
    ∀ {I : Type} [Finite I] (s : I → MarkedSubdivision P m),
      (∀ i j, b.test i (diagramData (v i)) (s j)) →
      ∀ p : P, ∀ᶠ r in nearCuts p,
        ∃ t, (∀ i, b.test i (diagramData (v i) ∘ r.arrow) t) ∧
          ∀ j, ((s j).pull r.arrow).refinedBy t

lemma HasCommonRefinements.resolves [Topology.PrismDescent.Descent] {ν : K → BoundaryPair}
    {b : GridCriterion}
    (h : b.HasCommonRefinements ν) : b.Resolves ν := by
  intro a
  apply RefinementSystem.resolves_of_refining
  intro P x l k p
  change List (MarkedGrid P a) at l
  have near := eventually_all.mpr fun j : Fin a.2 =>
    h (fun i => cellDiagram x.val (i, j)) (fun _ => track_valid ..)
      (fun i => x.property (i, j))
      (fun s : {d // d ∈ l} => s.val j)
      (fun i s => k s.val s.property (i, j)) p
  obtain ⟨U, u, near⟩ := near
  obtain ⟨V, sub, o, m⟩ := mem_nhds_iff.mp u
  refine ⟨V, o, m, ?_⟩
  intro Q f e
  choose t test receive using near ⟨Q, f⟩ (e.trans sub)
  exact ⟨t, fun i => test i.2 i.1, fun d hd j => receive j ⟨d, hd⟩⟩

end GridCriterion

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
