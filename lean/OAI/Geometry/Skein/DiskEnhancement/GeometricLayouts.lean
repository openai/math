import OAI.Geometry.Skein.CouponArray.AxialIsotopies
import OAI.Geometry.Skein.DiskEnhancement.ElementaryOperations
import OAI.Geometry.Skein.DiskEnhancement.GeometricComparison

/-!
Elementary disk layouts realize the geometric units, stacking and juxtaposition at each point.
-/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra CouponArray CouponArray.Diagram

namespace ElementaryLayouts
open FramedFamily Cylinder EnhancedSewing PhasedTangle CylinderReparam

variable {P : Topology.Prism}

abbrev SingleLayout := Rect Manifold.Collars.planeDisk Manifold.Collars.planeDisk

def degreeDefect (p : P) (c : Diagram.BoundaryFamily P) (a : ObjectFamily c.color) :=
  defect (e := (boundary c.boundaries p).edge) (a.get p)

variable {I J : Type} [Fintype I] [Fintype J]

structure RealizedAtPoint (p : P) (c : I → Diagram.BoundaryFamily P) (d : Diagram.BoundaryFamily P)
    (n : Operation (fun i => (c i).color) d.color) (r : I → SingleLayout) : Prop where
  uses_all (i : I) : i ∈ n.used
  place (i : I) (h : i ∈ n.used) : (n.leg p h).embedding = (r i).placement
  degreeDefect_evaluate (a : ∀ i, ObjectFamily (c i).color) :
    degreeDefect p d (n.evaluate a) = ∑ i, (r i).push (degreeDefect p (c i) (a i))

variable {p : P} {c : I → Diagram.BoundaryFamily P} {d : Diagram.BoundaryFamily P}
    {n : Operation (fun i => (c i).color) d.color} {r : I → SingleLayout}

lemma RealizedAtPoint.relabel (h : RealizedAtPoint p c d n r) {b : J → Diagram.BoundaryFamily P}
    {w : ∀ i, Operation (fun j => (b j).color) (c i).color}
    {u : DisjointUses w}
    (e : I ≃ J)
    (sw : ∀ i, e i ∈ (w i).used)
    (leg : ∀ i, ((w i).leg p (sw i)).embedding = .refl _)
    (hDefect : ∀ i (a : ∀ j, ObjectFamily (b j).color),
      degreeDefect p (c i) ((w i).evaluate a) = degreeDefect p (b (e i)) (a (e i)))
    {s : J → SingleLayout} (rs : ∀ i, r i = s (e i)) :
    RealizedAtPoint p b d (n.sub w u) s := by
  constructor
  · intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨⟨i, h.uses_all _⟩, sw i⟩
  · intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    intro _
    rw [n.leg_sub _ _ _ (h.uses_all i) (sw i)]
    change ((w i).leg p (sw i)).embedding.comp (n.leg p _).embedding = _
    rw [leg, h.place, rs]
    rfl
  · intro a
    refine (h.degreeDefect_evaluate (fun i => (w i).evaluate a)).trans ?_
    simp_rw [hDefect, rs]
    exact e.sum_comp (fun j => (s j).push (degreeDefect p (b j) (a j)))

variable {A B : ArrayIdx} {f : BarFamily P A B} {x : Layout P A} {y : Layout P B}

lemma of_plays
    (all : ∀ i, i ∈ n.used)
    (h : Cylinder.Realizes (a := fun i : n.used => (boundary (c i).boundaries p).edge)
      (b := (boundary d.boundaries p).edge) (fun i => r i) 0 (n.op p)) :
    RealizedAtPoint p c d n r := by
  refine ⟨all, fun i k => h.placement ⟨i, k⟩, fun a => ?_⟩
  classical
  have z := h.act (fun i => (a i).get p)
  rw [Cylinder.glueMarks, zero_add, finsum_eq_sum_of_fintype, add_comm, ← sub_eq_iff_eq_add] at z
  let e : n.used ≃ I := {
    toFun := Subtype.val
    invFun i := ⟨i, all i⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact z.trans (e.sum_comp (fun i => (r i).push (degreeDefect p (c i) (a i))))

lemma of_juxtapose (e : gridOperations.Acts f x y) (j : Cell B)
    (hit : ∀ i, f.hit i j)
    {r : Cell A → SingleLayout}
    (rooms : ∀ i, r i = ((f.eval p).rectangles i).embedding) :
    RealizedAtPoint p (boundaries x) (boundaries y j) (gridOperations.induce e j) r := by
  rw [funext rooms]
  exact of_plays hit (acts_on_tangles e j p)

lemma disk_one : DiskPlace.place 1 = .refl _ :=
  Manifold.Collars.OrientedEmbedding.ext_fun (funext fun _ => Subtype.ext
      (LittleDisks.Homothety.one_f (E := Diagram.Plane) _))

end ElementaryLayouts

end

end OAI.Geometry.Skein.DiskEnhancement

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra CouponArray CouponArray.Diagram

namespace ElementaryLayouts
open FramedFamily Cylinder EnhancedSewing PhasedTangle CylinderReparam

open TangleCategory

variable {P : Topology.Prism}

abbrev layout := (axial_onAxis 2).axis

abbrev placement := (axial 2).stationary Topology.Prism.unit

lemma conf_empty (f : DisjointPlacements (fun _ : Fin 0 => Manifold.Collars.planeDisk)
      Manifold.Collars.planeDisk) (x : Fin 0 → FrameRow) :
    f.conf x = SignedDisk.OrderedConfig.nil.config := by
  have e := f.markedPoint_field (fun i => unphasedBoundary (x i))
  rw [finsum_eq_sum_of_fintype, Fintype.sum_empty] at e
  exact spot_ext (congrArg Field.frame e)

lemma cast_nullary (a : DiskTuple P (Fin 0)) (x : Fin 0 → VertexLabel P) (p : P) :
    (a.horizontalBar.cast x 0).conf p = SignedDisk.OrderedConfig.nil.config := by
  rw [cast_littleDisks, conf_empty]

lemma conf_pairedBoundaries (f : DisjointPlacements (fun _ : Fin 2 => Manifold.Collars.planeDisk)
      Manifold.Collars.planeDisk) (x : Fin 2 → FrameRow) :
    (f.conf x).w = (pushConfig (f.e 0) (x 0)).w + (pushConfig (f.e 1) (x 1)).w := by
  have e := f.markedPoint_field (fun i => unphasedBoundary (x i))
  rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two, ← pushEndpoint_field, ← pushEndpoint_field] at e
  exact congrArg Field.frame e

lemma cast_layout (T : TangleOperations) (x : Fin 2 → VertexLabel Topology.Prism.unit)
    (p : Topology.Prism.unit) :
    (placement.horizontalBar.cast x 0).conf p =
      T.union layout.toSplitPlace ((x 0).conf p) ((x 1).conf p) := by
  rw [cylinderOperations_unique T cylinderOperations, cast_littleDisks]
  apply spot_ext
  rw [conf_pairedBoundaries, cylinderOperations.union_eq]
  rfl

end ElementaryLayouts

end

end OAI.Geometry.Skein.DiskEnhancement

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra CouponArray CouponArray.Diagram

namespace ElementaryLayouts
open FramedFamily Cylinder EnhancedSewing PhasedTangle CylinderReparam

abbrev halfSubdivisionLayout (i : Cell (1, 2)) : SingleLayout :=
  ⟨.refl _, (binarySubdivision .half).get i.2⟩

variable [IntervalOperations] (j : StackLayout gridOperations) {x y z : FrameRow}
  (p : NonemptyFiber x y) (q : NonemptyFiber y z)

lemma pointRealization (t : Topology.Prism.unit) :
    RealizedAtPoint t (boundaries (composablePair p q))
      (boundaries (stackedOutput (feasibleOf (nonemptyFiberComp p q))) (0, 0))
      (gridOperations.induce (j.realizesStacking (feasibleOf p) (feasibleOf q)) (0, 0))
        halfSubdivisionLayout := by
  apply of_juxtapose _ _ (fun _ => DisjointTuple.hit ..)
  intro i
  have h : ((binaryStack Topology.Prism.unit).eval t).hit i (0, 0) := ⟨trivial, trivial⟩
  unfold binaryStack at h
  rw [Bar.rectangles, Incidence.mapAlgebra h.1, Incidence.mapAlgebra h.2]
  unfold halfSubdivisionLayout
  rw [← disk_one]
  rfl

abbrev juxtaposed (p : NonemptyFiber x y) (q : NonemptyFiber y z) :
    Operation (fun i => ((composablePair p q).edgeColor i).out)
      (pointColor (nonemptyFiberComp p q)).out :=
  (geometricStackGenerator x y z).useOperations _ (pairVariables_disjointInputs p q)

lemma juxtaposed_uses_all (i : Cell (1, 2)) : i ∈ (juxtaposed p q).used := by
  rcases both_orderedSystem i with rfl|rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

lemma juxtaposed_place (t : Topology.Prism.unit) (i : Cell (1, 2)) (h) :
    (juxtaposed p q).placement t (i := i) h = (halfSubdivisionLayout i).placement := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  have L := joinSpec (e := boundaryPair x y) (d := boundaryPair y z) rfl .half
  rcases both_orderedSystem i with rfl|rfl
  · apply Eq.trans _ L.placeL
    exact congrArg (fun a => a.embedding.f)
      ((geometricStackGenerator x y z).leg_useOperations _ (pairVariables_disjointInputs p q) t false
        (j := (0, 0)) rfl)
  · apply Eq.trans _ L.placeR
    exact congrArg (fun a => a.embedding.f)
      ((geometricStackGenerator x y z).leg_useOperations _ (pairVariables_disjointInputs p q) t true
        (j := (0, 1)) rfl)

lemma juxtaposed_act (t : Topology.Prism.unit)
    (a : ∀ i, ObjectFamily ((composablePair p q).edgeColor i).out) :
    ((juxtaposed p q).evaluate a).get t =
      concat (e := boundaryPair x y) (d := boundaryPair y z)
        ((a (0, 0)).get t) ((a (0, 1)).get t) rfl .half := by
  change (joinOp (e := boundaryPair x y) (d := boundaryPair y z) rfl .half).insert
    (fun i => ((pairVariables p q i).evaluate a).get t) = _
  unfold concat
  congr 1
  funext i
  cases i <;> rfl

lemma agreed (a : ∀ i, ObjectFamily ((composablePair p q).edgeColor i)) :
    (stackTerm j p q).evaluate (fun i => (a i).out) =
      (juxtaposed p q).evaluate (fun i => (a i).out) := by
  apply ObjectFamily.ext
  intro t
  rw [juxtaposed_act]
  apply defect_inj (e := boundaryPair x z)
  rw [concat_defect]

  refine ((pointRealization j p q t).degreeDefect_evaluate a).trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fin.sum_univ_two]
  rfl

end ElementaryLayouts

theorem realizesStack [CylinderReparam.IntervalOperations] (j : StackLayout gridOperations) :
    RealizesStack j := by
  intro x y z p q
  let a i := (gridOperations.available ((composablePair p q).edgeColor i)).some
  refine Operation.ext_seed _ ?_ (ElementaryLayouts.agreed j p q a) ?_
  · exact Set.ext fun i => iff_of_true
      ((ElementaryLayouts.pointRealization j p q Topology.Prism.unit.point).uses_all i) (ElementaryLayouts.juxtaposed_uses_all p q i)
  · intro i h k t
    exact ((ElementaryLayouts.pointRealization j p q t).place i h).trans
      (ElementaryLayouts.juxtaposed_place p q t i k).symm

end

end OAI.Geometry.Skein.DiskEnhancement

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra CouponArray CouponArray.Diagram

theorem connectedDiskPlacements : ConnectedDiskPlacements := by
  intro m x y
  obtain ⟨p, l, r⟩ :=
    littleDisks_path (x.eval Topology.Prism.unit.point) (y.eval Topology.Prism.unit.point)
  refine ⟨Topology.Prism.interval, Topology.Prism.const _ 0, Topology.Prism.const _ 1, p, ?_, ?_⟩
  · apply DisjointTuple.eval_ext
    intro t
    rw [Subsingleton.elim t Topology.Prism.unit.point]
    exact l
  · apply DisjointTuple.eval_ext
    intro t
    rw [Subsingleton.elim t Topology.Prism.unit.point]
    exact r

theorem surjectiveEvaluation : SurjectiveEvaluation := by
  intro P r c n
  obtain ⟨b, h, k⟩ := extend_act_at c.pp _ (n.get Topology.Prism.unit.point)
  refine ⟨⟨b, h⟩, ObjectFamily.ext (fun t => ?_)⟩
  rw [Subsingleton.elim t Topology.Prism.unit.point]
  exact k

def horizontalSystem : HorizontalSystem gridOperations where
  push := HorizontalBar.cast
  pick := HorizontalBar.cast_pick
  seq := HorizontalBar.cast_seq
  pull _ _ _ := rfl
  boundaryFamily_play _ _ _ := rfl

end

end OAI.Geometry.Skein.DiskEnhancement

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra CouponArray CouponArray.Diagram

namespace ElementaryLayouts
open FramedFamily Cylinder EnhancedSewing PhasedTangle CylinderReparam

variable {P : Topology.Prism} {k : ℕ}

abbrev jointLayout (s : HorizontalRow P k) (i : Fin k) := boundaries s.box (i, 0)

def component (a : DiskTuple P (Fin k)) (t : P) (i : Fin k) : SingleLayout :=
  ⟨(familyPlacement a t).e i, 1⟩

lemma horizontalRealization {a : DiskTuple P (Fin k)} {p : HorizontalRow P k}
    {q : HorizontalRow P 1}
    (e : horizontalSystem.Shifts a.horizontalBar p q) (t : P) :
    RealizedAtPoint t (jointLayout p) (jointLayout q 0) (horizontalSystem.horizontalTerm e 0)
      (component a t) := by
  have R : RealizedAtPoint t (boundaries p.box) (jointLayout q 0)
      (gridOperations.induce e.box (0, 0)) (fun i => component a t i.1) := by
    have hit (i : Cell (k, 1)) : (horizontal a.horizontalBar 1).hit i (0, 0) :=
      ⟨trivial, Subsingleton.elim (α := Fin 1) ..⟩
    apply of_juxtapose _ _ hit
    intro i
    have h : ((horizontal a.horizontalBar 1).eval t).hit i (0, 0) := hit i
    rw [Bar.rectangles, Incidence.mapAlgebra h.1, Incidence.mapAlgebra h.2]
    rfl

  let d : Cell (k, 1) ≃ Fin k := {
    toFun := Prod.fst
    invFun i := (i, 0)
    left_inv i := Prod.ext rfl (Subsingleton.elim (α := Fin 1) ..)
    right_inv _ := rfl }
  let D := ordinarySyntax gridOperations P
  let w (i : Cell (k, 1)) : Operation p.face (p.box.edgeColor i) :=
    D.select p.face (d i) (RectangleOperations.eye p i)
  have u : DisjointUses w := D.disjointInputs_pre p.face d d.injective (RectangleOperations.eye p)
  have sw : ∀ i, d i ∈ (w i).used := by rintro ⟨i,j⟩; fin_cases j; rfl
  refine R.relabel (b := jointLayout p) (w := w) (u := u) d sw ?_ ?_ (s := component a t) ?_
  · rintro ⟨i, j⟩; fin_cases j; rfl
  · rintro ⟨i, j⟩ b; fin_cases j; rfl
  · intro i; rfl

abbrev realizationAtBase (s : VerticalColumn P k) (i : Fin k) := boundaries s.box (0, i)

def pairedLayout (a : HeightTuple P k) (t : P) (i : Fin k) : SingleLayout :=
  ⟨.refl _, (a.eval t).get i⟩

lemma verticalRealization [IntervalOperations] (a : HeightTuple P k) (s : VerticalColumn P k)
    (t : P) :
    RealizedAtPoint t (realizationAtBase s) (realizationAtBase (s.cut a.verticalBar) 0)
      (horizontalSystem.verticalTerm s a.verticalBar 0) (pairedLayout a t) := by
  have R : RealizedAtPoint t (boundaries s.box) (realizationAtBase (s.cut a.verticalBar) 0)
      (gridOperations.induce (horizontalSystem.play_cut s a.verticalBar) (0, 0)) (fun i => pairedLayout a t i.2) := by
    have hit (i : Cell (1, k)) : (vertical 1 a.verticalBar).hit i (0, 0) :=
      ⟨Subsingleton.elim (α := Fin 1) .., trivial⟩
    apply of_juxtapose _ _ hit
    intro i
    have h : ((vertical 1 a.verticalBar).eval t).hit i (0, 0) := hit i
    rw [Bar.rectangles, Incidence.mapAlgebra h.1, Incidence.mapAlgebra h.2, pairedLayout, ←disk_one]
    rfl

  let d : Cell (1, k) ≃ Fin k := {
    toFun := Prod.snd
    invFun i := (0, i)
    left_inv i := Prod.ext (Subsingleton.elim (α := Fin 1) ..) rfl
    right_inv _ := rfl }
  let D := ordinarySyntax gridOperations P
  let w (i : Cell (1, k)) : Operation s.face (s.box.edgeColor i) :=
    D.select s.face (d i) rfl
  have u : DisjointUses w :=
    D.disjointInputs_pre s.face d d.injective (x := s.box.edgeColor) (fun _ => rfl)
  refine R.relabel (b := realizationAtBase s) (w := w) (u := u) d
    (fun _ => rfl) ?_ ?_ (s := pairedLayout a t) ?_
  · intro i; rfl
  · intro i b; rfl
  · intro i; rfl

end ElementaryLayouts

end

end OAI.Geometry.Skein.DiskEnhancement

/-! ## Geometric layout primitives -/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra CouponArray CouponArray.Diagram

open FramedFamily Cylinder EnhancedSewing PhasedTangle CylinderReparam
open ElementaryLayouts

theorem verticalGeneratorLaws [IntervalOperations] : VerticalGeneratorLaws horizontalSystem where
  pureGenerators s z t a := by
    apply defect_inj (e := boundaryPair ((s.pt 0).conf t) ((s.pt 0).conf t))
    refine ((verticalRealization z s t).degreeDefect_evaluate a).trans ?_
    rw [Fintype.sum_empty]
    exact (constantDecoration_defect _).symm

  realizes_reparamScene s z t := by
    have R := verticalRealization z s t
    have H := rescaleSpec (boundaryPair ((s.pt 0).conf t) ((s.pt 1).conf t)) ((z.get 0).get t)
    constructor
    · intro a
      apply defect_inj (e := boundaryPair ((s.pt 0).conf t) ((s.pt 1).conf t))
      refine (R.degreeDefect_evaluate a).trans ?_
      rw [Fin.sum_univ_one]
      exact (H.charge ((a 0).get t)).symm
    · intro h
      exact (congrArg Manifold.Collars.OrientedEmbedding.f (R.place 0 h)).trans H.place.symm
  binaryComparison s z t := by
    have R := verticalRealization z s t
    have H := joinSpec (e := boundaryPair ((s.pt 0).conf t) ((s.pt 1).conf t))
      (d := boundaryPair ((s.pt 1).conf t) ((s.pt 2).conf t)) rfl ((standardSplit z).get t)
    constructor
    · intro a
      apply defect_inj (e := boundaryPair ((s.pt 0).conf t) ((s.pt 2).conf t))
      refine (R.degreeDefect_evaluate a).trans ?_
      rw [Fin.sum_univ_two]
      exact (H.charge ((a 0).get t) ((a 1).get t)).symm
    · intro h
      exact (congrArg Manifold.Collars.OrientedEmbedding.f (R.place 0 h)).trans H.placeL.symm
    · intro h
      exact (congrArg Manifold.Collars.OrientedEmbedding.f (R.place 1 h)).trans H.placeR.symm

private lemma rectangle_one (f : Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk
      Manifold.Collars.planeDisk) :
    (Rect.mk f 1).placement.f = Prod.map f.f id :=
  funext fun _ => Prod.ext rfl (Subtype.ext (LittleDisks.Homothety.one_f (E := ℝ) _))

private lemma elementaryLayoutsLaw (T : TangleCategory.TangleOperations) :
    JuxtapositionLaw horizontalSystem T layout.toSplitPlace placement where
  push x := by
    funext j
    fin_cases j
    apply VertexLabel.ext
    intro t
    exact cast_layout T (pairedBoundaries x) t

  binaryComparison x y _ _ l t := by
    have R := horizontalRealization l t
    constructor
    · intro a
      apply defect_inj (e := boundaryPair (mergedBoundary T layout.toSplitPlace x)
          (mergedBoundary T layout.toSplitPlace y))
      refine (R.degreeDefect_evaluate a).trans ?_
      rw [Fin.sum_univ_two]
      exact (beside_charge T layout.toSplitPlace x y ((a 0).get t) ((a 1).get t)).symm
    · intro h
      exact (congrArg Manifold.Collars.OrientedEmbedding.f (R.place 0 h)).trans
        ((rectangle_one layout.l).trans (y_l T layout.toSplitPlace x y).symm)
    · intro h
      exact (congrArg Manifold.Collars.OrientedEmbedding.f (R.place 1 h)).trans
        ((rectangle_one layout.r).trans (y_r T layout.toSplitPlace x y).symm)

theorem horizontalBoundaryLaws : HorizontalBoundaryLaws horizontalSystem where
  push d x := by
    funext j
    fin_cases j
    apply VertexLabel.ext
    intro t
    exact cast_nullary d x t
  pureGenerators _ _ _ l t a := by
    apply defect_inj (e := boundaryPair emptyBoundary emptyBoundary)
    refine ((horizontalRealization l t).degreeDefect_evaluate a).trans ?_
    rw [Fintype.sum_empty]
    exact (constantDecoration_defect _).symm
  pairedBoundaries T := ⟨layout, placement, elementaryLayoutsLaw T⟩

end

end OAI.Geometry.Skein.DiskEnhancement
