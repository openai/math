import OAI.Geometry.ExoticSphere.Holonomy.ReflectedContexts
import OAI.Geometry.Skein.SpatialAlgebra.AlgebraOfDiagram
import OAI.Geometry.Skein.SpatialAlgebra.Restriction
import OAI.Geometry.Skein.VacuumPlacement.Families
import OAI.Geometry.Skein.VacuumPlacement.Tensor

/-!
Ordered presentations turn simultaneous placements into operations compatible with composition and
pullback.
-/

namespace OAI.Geometry.Skein.VacuumPlacement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open EnhancedSewing SpatialAlgebra ExoticSphere.Holonomy PhasedTangle Cylinder
open Function Set

variable {h : PhaseMode} {M N K : Manifold.Collars.CollaredPiece 2} {X Y Z : ChamberFamily}
  {P Q : Topology.Prism}

abbrev colors (h : PhaseMode) (P : Topology.Prism) (X : ChamberFamily) := plainColor h P ∘ X.chamber

abbrev emptyColor (h : PhaseMode) (P : Topology.Prism) (X : ChamberFamily) (i : X.ι) :
    ObjectFamily (colors h P X i) :=
  vacuumLabel ..

namespace Component

def redirect (l : Component M Y) {i : Y.ι} (e : l.i = i) :
    Manifold.Collars.OrientedEmbedding M.inside (Y.interior i) :=
  e ▸ l.place

lemma shift (l : Component M Y) {i : Y.ι} (e : l.i = i) :
    mk i (l.redirect e) = l := by cases e; rfl

lemma route_eq (l : Component M Y) {i : Y.ι} {p : Manifold.Collars.OrientedEmbedding M.inside
      (Y.interior i)}
    (h : l = ⟨i,p⟩) (e : l.i = i) : l.redirect e = p := by cases h; rfl

end Component

namespace Placement

def PP (f : P → Placement X Y) : Prop :=
  ∀ i, ∃ (j : Y.ι) (p : P → Manifold.Collars.OrientedEmbedding (X.interior i) (Y.interior j)),
    (∀ t, (f t).component i = ⟨j, p t⟩) ∧ PlacementPiecewiseSmooth p

lemma pp_const (P : Topology.Prism) (s : Placement X Y) : PP (fun _ : P => s) :=
  fun i => ⟨_, _, fun _ => rfl, .const (s.place i)⟩

def imageFamily (f : P → Placement X Y) (j : Y.ι) : Set X.ι :=
  {i | ∀ t, (f t).route i = j}

lemma PP.imageFamily {f : P → Placement X Y} (h : PP f) (t : P) (i : X.ι) (j : Y.ι) :
    i ∈ Placement.imageFamily f j ↔ (f t).route i = j := by
  refine ⟨fun a => a t, fun a r => ?_⟩
  obtain ⟨j, p, u, _⟩ := h i
  exact (congrArg Component.i (u r)).trans ((congrArg Component.i (u t)).symm.trans a)

def fiberPlacement (f : P → Placement X Y) (j : Y.ι) (t : P) :
    DisjointPlacements (fun i : imageFamily f j => X.interior i) (Y.interior j) where
  e i := ((f t).component i).redirect (i.prop t)
  disjointImages := by
    intro i k ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    apply ne ∘ Subtype.ext
    suffices (f t).pt ⟨i, x⟩ = (f t).pt ⟨k, y⟩ from congrArg Sigma.fst ((f t).inj this)
    change Component.pt _ x = Component.pt _ y
    rw [← Component.shift _ (i.prop t), ← Component.shift _ (k.prop t)]
    exact congrArg (fun z => (⟨j, z⟩ : Y.TotalSpace)) e.symm

lemma PP.fiberPlacement {f : P → Placement X Y} (h : PP f) (j : Y.ι) :
    DisjointPlacementsPiecewiseSmooth (Placement.fiberPlacement f j) := by
  rintro ⟨i, hi⟩
  obtain ⟨k, p, u, c⟩ := h i
  have : j = k := (hi P.point).symm.trans (congrArg Component.i (u P.point))
  cases this
  have e : (fun t => (Placement.fiberPlacement f j t).e ⟨i, hi⟩) = p :=
    funext fun t => Component.route_eq _ (u t) (hi t)
  exact e.symm ▸ c

variable {f : P → Placement X Y}

def outputOperation (h : PhaseMode) (a : PP f) (j : Y.ι) :
    Operation (colors h P X) (colors h P Y j) where
  used := imageFamily f j
  operationFamily := vacuumFamily h (a.fiberPlacement j)

lemma used (h : PhaseMode) (a : PP f) (t : P) (i : X.ι) (j : Y.ι) :
    i ∈ (outputOperation h a j).used ↔ (f t).route i = j := a.imageFamily t i j

lemma disjoint_inputs (h : PhaseMode) (a : PP f) : DisjointUses (outputOperation h a) :=
  fun _ _ _ hj hk => (hj P.point).symm.trans (hk P.point)

lemma say_emptyColor (h : PhaseMode) (a : PP f) (j : Y.ι) :
    (outputOperation h a j).evaluate (emptyColor h P X) = emptyColor h P Y j :=
  ObjectFamily.ext fun t => (vacuumOperation h (fiberPlacement f j t)).insert_inputs

lemma spot (h : PhaseMode) (a : PP f) (t : P) (i : X.ι) (j : Y.ι)
    (g : i ∈ (outputOperation h a j).used) :
    (f t).component i = ⟨j, (outputOperation h a j).placement t g⟩ :=
  (Component.shift _ (g t)).symm

lemma outputOperation_eq (a : PP f) (j : Y.ι) (w : Operation (colors h P X) (colors h P Y j))
    (u : ∀ i, i ∈ w.used ↔ (f P.point).route i = j)
    (m : w.evaluate (emptyColor h P X) = emptyColor h P Y j)
    (e : ∀ t i (g : i ∈ w.used), (f t).component i = ⟨j, w.placement t g⟩) :
    outputOperation h a j = w :=
  vacuumOperation_ext (Set.ext fun i => (used h a P.point i j).trans (u i).symm)
    ((say_emptyColor h a j).trans m.symm)
    (fun t i k g => Component.route_eq _ (e t i g) (k t))

abbrev expression (h : PhaseMode) (s : Placement X Y) :=
  outputOperation h (pp_const Topology.Prism.unit s)

abbrev pointRow (h : PhaseMode) := colors h Topology.Prism.unit

lemma cast_expression (h : PhaseMode) (a : PP f) (t : P) (j : Y.ι) :
    expression h (f t) j = (outputOperation h a j).pull (Topology.Prism.const Topology.Prism.unit
        t) :=
  outputOperation_eq _ j _ (fun i => used h a t i j)
    (congrArg (ObjectFamily.pull · (Topology.Prism.const Topology.Prism.unit t))
        (say_emptyColor h a j))
    (fun _ i g => spot h a t i j g)

lemma used_expression (h : PhaseMode) (s : Placement X Y) (i : X.ι) (j : Y.ι) :
    i ∈ (s.expression h j).used ↔ s.route i = j :=
  used h _ Topology.Prism.unit.point i j

lemma gap (h : PhaseMode) (s : Placement X Y) : DisjointUses (s.expression h) :=
  disjoint_inputs h _

lemma expression_seq (h : PhaseMode) (s : Placement X Y) (t : Placement Y Z) (k : Z.ι) :
    (s.seq t).expression h k = (t.expression h k).sub (s.expression h) (gap h s) := by
  have u :
      ∀ i, i ∈ ((t.expression h k).sub (s.expression h) (gap h s)).used ↔ t.route (s.route i) =
        k := by
    simp [Operation.used_sub, used_expression, eq_comm]
  refine outputOperation_eq _ k _ u ?_ ?_
  · rw [apply_substitute]
    unfold expression
    simp_rw [say_emptyColor]
  · intro r i hi
    cases (u i).mp hi
    have l := (t.expression h _).leg_sub (s.expression h) (gap h s) r
      ((used_expression h t (s.route i) _).mpr rfl) ((used_expression h s i _).mpr rfl)
    have e := congrArg Leg.embedding l
    exact congrArg (Component.mk (t.route (s.route i))) e.symm

lemma expression_inclusion (h : PhaseMode) (X : ChamberFamily) (i : X.ι) :
    (inclusion X i).expression h i = Operation.var _ () := by
  apply outputOperation_eq
  · rintro ⟨⟩
    exact iff_of_true rfl rfl
  · rfl
  · rintro t ⟨⟩ _
    rfl

abbrev unaryExpression (h : PhaseMode) (M N : Manifold.Collars.CollaredPiece 2)
    (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) :=
  phasedUnary (emptyInsertions.one h M N p)

lemma expression_one (h : PhaseMode) (M N : Manifold.Collars.CollaredPiece 2)
    (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    (one M N p).expression h () = (vertexUnary (unaryExpression h M N p)).operation _ _
      injective_id := by
  apply outputOperation_eq
  · rw [OperationFamily.used_operation]
    rintro ⟨⟩
    exact iff_of_true ⟨_, rfl⟩ rfl
  · exact ObjectFamily.ext fun _ => congrArg decoratedTangle (emptyInsertions.unary_empty h M N p)
  · rintro t ⟨⟩ _
    have e :=
      (vertexUnary (unaryExpression h M N p)).leg_operation (pointRow h (.one M)) _ injective_id t
        ()
    exact congrArg (Component.mk (M := M) (Y := .one N) ()) (congrArg Leg.embedding e).symm

abbrev boolRow (h : PhaseMode) (M N : Manifold.Collars.CollaredPiece 2) (b : Bool) :=
  vertex (paired (nil h M) (nil h N) b)

def pairVariables (h : PhaseMode) (M N : Manifold.Collars.CollaredPiece 2) :
    (b : Bool) → Operation (pointRow h (.pair (.one M) (.one N))) (boolRow h M N b) :=
  both (Operation.var (pointRow h (.pair (.one M) (.one N))) (.inl ()))
    (Operation.var (pointRow h (.pair (.one M) (.one N))) (.inr ()))

lemma pairVariables_apart (h : PhaseMode) (M N : Manifold.Collars.CollaredPiece 2) :
    DisjointUses (pairVariables h M N) := by
  rintro (_|_) (_|_) (a|a) e f
    <;> first | rfl | (cases mem_singleton_iff.mp e <;> cases mem_singleton_iff.mp f)

abbrev binaryExpression (h : PhaseMode) (M N K : Manifold.Collars.CollaredPiece 2)
    (p : TangleCategory.SplitPlace M.inside N.inside K.inside) :=
  constantFamilyOperationFamily Topology.Prism.unit (phasedBinary
      (emptyInsertions.binaryOp h M N K p))

lemma expression_two (h : PhaseMode) (M N K : Manifold.Collars.CollaredPiece 2)
    (p : TangleCategory.SplitPlace M.inside N.inside K.inside) :
    (two M N K p).expression h () = (binaryExpression h M N K p).useOperations _
      (pairVariables_apart h M N) := by
  apply outputOperation_eq
  · rintro (_|_)
    · exact iff_of_true ⟨false, rfl⟩ rfl
    · exact iff_of_true ⟨true, rfl⟩ rfl
  · exact ObjectFamily.ext fun _ => congrArg decoratedTangle
      (emptyInsertions.binary_empty h M N K p)
  · rintro t (_|_) _
    · have e := (binaryExpression h M N K p).leg_useOperations _ (pairVariables_apart h M N) t
        (i := false) (j := .inl ()) rfl
      exact congrArg (Component.mk (M := M) (Y := .one K) ()) (congrArg Leg.embedding e).symm
    · have e := (binaryExpression h M N K p).leg_useOperations _ (pairVariables_apart h M N) t
        (i := true) (j := .inr ()) rfl
      exact congrArg (Component.mk (M := N) (Y := .one K) ()) (congrArg Leg.embedding e).symm

end Placement

end

end OAI.Geometry.Skein.VacuumPlacement

namespace OAI.Geometry.Skein.VacuumPlacement.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing SpatialAlgebra ExoticSphere.Holonomy PhasedTangle OAI.CategoryTheory.DG
open scoped OAI.CategoryTheory.DG.Multimap
open Placement

universe w
variable {h : PhaseMode} {M N K : Manifold.Collars.CollaredPiece 2} {X Y Z X' Y' : ChamberFamily}
variable (A : SpatialAlgebra.Algebra (allSignatures h))

abbrev algebraAction (P : Topology.Prism) (X : ChamberFamily) := A.cat ∘ colors h P X

abbrev components (X : ChamberFamily) := algebraAction A Topology.Prism.unit X

variable {P : Topology.Prism} {f : P → Placement X Y}

def mapValues (a : PP f) (F : LaxLabels.{w} MarkedDG) (x : ∀ i, F.obj (algebraAction A P X i))
    (j : Y.ι) :
    F.obj (algebraAction A P Y j) :=
  (A.partialAction (outputOperation h a j)).evalLabels F x

abbrev step (s : Placement X Y) := mapValues A (pp_const Topology.Prism.unit s)

variable (F : LaxLabels.{w} MarkedDG) (x : ∀ i, F.obj (components A X i))

lemma step_eq (s : Placement X Y) (j : Y.ι) :
    step A s F x j = (A.partialAction (s.expression h j)).evalLabels F x :=
  rfl

lemma step_agree (s : Placement X Y) (x' : ∀ i, F.obj (components A X i)) (j : Y.ι)
    (h : ∀ i, s.route i = j → x i = x' i) :
    step A s F x j = step A s F x' j := by
  rw [step_eq, step_eq, Algebra.partialAction_toArrow, Algebra.partialAction_toArrow]
  exact congrArg _ (funext fun i => h i ((used_expression _ s i j).mp i.prop))

lemma step_seq (s : Placement X Y) (t : Placement Y Z) :
    step A (s.seq t) F x = step A t F (step A s F x) := by
  funext k
  rw [step_eq, expression_seq, Algebra.partialAction_sub]
  unfold SupportedMap.evalLabels
  rw [IndexedTensor.substitute_eval]
  rfl

lemma step_inclusion (i : X.ι) (z : ∀ j, F.obj (components A (.one (X.chamber i)) j)) :
    step A (.inclusion X i) F z i = z () := by
  rw [step_eq, expression_inclusion, Algebra.partialAction_var, SupportedMap.evalLabels,
      IndexedTensor.input_var]

lemma step_component (s : Placement X Y) (i : X.ι) (j : Y.ι)
    (h : ∀ k, s.route k = j → k = i) :
    step A s F x j = step A ((Placement.inclusion X i).seq s) F (fun _ => x i) j := by
  rw [step_seq]
  apply step_agree
  intro k e
  have := h k e
  subst k; rw [step_inclusion]

lemma step_id (i : X.ι) :
    step A (.id X) F x i = x i :=
  (step_component A F x (.id X) i i (fun _ h => h)).trans
    (step_inclusion A F i (fun _ => x i))

lemma step_inl (Y : ChamberFamily) (i : X.ι) :
    step A (.inl X Y) F x (.inl i) = x i :=
  (step_component A F x (.inl X Y) i (.inl i) (fun _ e => Sum.inl_injective e)).trans
    (step_inclusion A F (X := X.pair Y) (.inl i) (fun _ => x i))

lemma step_inr (Y : ChamberFamily) (i : X.ι) :
    step A (.inr Y X) F x (.inr i) = x i :=
  (step_component A F x (.inr Y X) i (.inr i) (fun _ e => Sum.inr_injective e)).trans
    (step_inclusion A F (X := Y.pair X) (.inr i) (fun _ => x i))

variable (z : ∀ i, F.obj (components A (X.pair X') i))

lemma step_pair_inl (s : Placement X Y) (t : Placement X' Y') (j : Y.ι) :
    step A (s.pair t) F z (.inl j) = step A s F (fun i => z (.inl i)) j := by
  let d i := z (.inl i)
  calc
    _ = step A (s.pair t) F (step A (.inl X X') F d) (.inl j) := by
      apply step_agree
      rintro (i|i) e
      · exact (step_inl A F d X' i).symm
      · cases e
    _ = step A (s.seq (.inl Y Y')) F d (.inl j) :=
      congrFun (step_seq A F d (.inl X X') (s.pair t)).symm (.inl j)
    _ = _ := by rw [step_seq, step_inl]

lemma step_pair_inr (s : Placement X Y) (t : Placement X' Y') (j : Y'.ι) :
    step A (s.pair t) F z (.inr j) = step A t F (fun i => z (.inr i)) j := by
  let d i := z (.inr i)
  calc
    _ = step A (s.pair t) F (step A (.inr X X') F d) (.inr j) := by
      apply step_agree
      rintro (i|i) e
      · cases e
      · exact (step_inr A F d X i).symm
    _ = step A (t.seq (.inr Y Y')) F d (.inr j) :=
      congrFun (step_seq A F d (.inr X X') (s.pair t)).symm (.inr j)
    _ = _ := by rw [step_seq, step_inr]

lemma step_one (p : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    (z : ∀ i, F.obj (components A (.one M) i)) :
    step A (.one M N p) F z () =
      F.map (A.unary (vertexUnary (unaryExpression h M N p))) (z ()) := by
  rw [step_eq, expression_one, Algebra.partialAction_operation, SupportedMap.evalLabels,
      Multimap.localize_eval,
    Algebra.unary, Multimap.unary_eval]
  exact congrArg _ (funext fun i => IndexedTensor.input_var ..)

lemma step_two (p : TangleCategory.SplitPlace M.inside N.inside K.inside)
    (z : ∀ i, F.obj (components A (.pair (.one M) (.one N)) i)) :
    step A (.two M N K p) F z () =
      F.map (A.binaryAction (binaryExpression h M N K p)) (F.pair (z (.inl ())) (z (.inr ()))) := by
  rw [step_eq, expression_two, Algebra.partialAction_useOperations, SupportedMap.evalLabels,
      Multimap.substituteSupported_eval,
    Algebra.binaryAction, Multimap.binary_eval]
  apply congrArg
  funext b
  cases b
  · change (A.partialAction (Operation.var (pointRow h (.pair (.one M) (.one N))) (.inl ()))).eval
      _ = z (.inl ())
    rw [Algebra.partialAction_var, IndexedTensor.input_var]
  · change (A.partialAction (Operation.var (pointRow h (.pair (.one M) (.one N))) (.inr ()))).eval
      _ = z (.inr ())
    rw [Algebra.partialAction_var, IndexedTensor.input_var]

abbrev realizationP (P : Topology.Prism) (X : ChamberFamily) := TensorObjects (algebraAction A P X)

abbrev realization (X : ChamberFamily) := realizationP A Topology.Prism.unit X

def comparisonP (a : PP f) : realizationP A P X ⟶ realizationP A P Y :=
  TensorObjects.mapOnInputs (fun j => A.partialAction (outputOperation h a j))
    (A.partialAction_disjointUses _ (disjoint_inputs h a))
    (fun i => ⟨(f P.point).route i,
      by rw [Algebra.partialAction_scope, used h a P.point]⟩)

abbrev comparison (s : Placement X Y) : realization A X ⟶ realization A Y :=
  comparisonP A (pp_const Topology.Prism.unit s)

lemma comparisonP_enumeration (a : PP f) (z : ∀ i, F.obj (algebraAction A P X i)) :
    F.map (comparisonP A a) (TensorObjects.enumeration _ F z) = TensorObjects.enumeration _ F
      (mapValues A a F z) :=
  TensorObjects.mapOnInputs_enumeration ..

lemma comparison_enumeration (s : Placement X Y) :
    F.map (comparison A s) (TensorObjects.enumeration _ F x) = TensorObjects.enumeration _ F
      (step A s F x) :=
  comparisonP_enumeration ..

lemma comparison_id (X : ChamberFamily) : comparison A (.id X) = 𝟙 _ := by
  apply TensorObjects.ext; intro F x
  rw [comparison_enumeration, F.map_id, funext (step_id A F x)]

lemma comparison_seq (s : Placement X Y) (t : Placement Y Z) :
    comparison A (s.seq t) = comparison A s ≫ comparison A t := by
  apply TensorObjects.ext; intro F x
  rw [F.map_comp, comparison_enumeration, comparison_enumeration, comparison_enumeration, step_seq]

abbrev unitIso : realization A .none ≅ 𝟙_ MarkedDG :=
  TensorObjects.none _

abbrev singleComponent (M : Manifold.Collars.CollaredPiece 2) :
    realization A (.one M) ≅ A.cat (plainColor h Topology.Prism.unit M) :=
  TensorObjects.single _

abbrev cut (X Y : ChamberFamily) : realization A (X.pair Y) ≅ realization A X ⊗ realization A Y :=
  TensorObjects.split _

lemma cut_enumeration :
    F.map (cut A X X').hom (TensorObjects.enumeration _ F z) =
      F.pair (TensorObjects.enumeration (components A X) F (fun i => z (.inl i)))
        (TensorObjects.enumeration (components A X') F (fun i => z (.inr i))) :=
  TensorObjects.split_enumeration ..

lemma singleComponent_enumeration (z : ∀ i, F.obj (components A (.one M) i)) :
    F.map (singleComponent A M).hom (TensorObjects.enumeration _ F z) = z () :=
  TensorObjects.single_enumeration ..

lemma comparison_pair (s : Placement X Y) (t : Placement X' Y') :
    comparison A (s.pair t) ≫ (cut A Y Y').hom =
      (cut A X X').hom ≫ (comparison A s ⊗ₘ comparison A t) := by
  apply TensorObjects.ext; intro F x
  rw [F.map_comp, comparison_enumeration, cut_enumeration, F.map_comp, cut_enumeration,
      F.map_tensor,
    comparison_enumeration, comparison_enumeration]
  simp_rw [step_pair_inl, step_pair_inr]

lemma comparison_one (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    comparison A (.one M N p) ≫ (singleComponent A N).hom =
      (singleComponent A M).hom ≫ A.unary (vertexUnary (unaryExpression h M N p)) := by
  apply TensorObjects.ext; intro F x
  rw [F.map_comp, comparison_enumeration, singleComponent_enumeration, F.map_comp,
      singleComponent_enumeration, step_one]

lemma comparison_two (p : TangleCategory.SplitPlace M.inside N.inside K.inside) :
    comparison A (.two M N K p) ≫ (singleComponent A K).hom =
      (cut A (.one M) (.one N)).hom ≫
        ((singleComponent A M).hom ⊗ₘ (singleComponent A N).hom) ≫ A.binaryAction
          (binaryExpression h M N K p) := by
  apply TensorObjects.ext; intro F x
  rw [F.map_comp, comparison_enumeration, singleComponent_enumeration, F.map_comp, cut_enumeration,
      F.map_comp,
    F.map_tensor, singleComponent_enumeration, singleComponent_enumeration, step_two]

lemma comparison_ru (X : ChamberFamily) :
    comparison A (.inl X .none) ≫ (cut A X .none).hom ≫
      (𝟙 _ ⊗ₘ (unitIso A).hom) = (ρ_ _).inv := by
  apply TensorObjects.ext; intro F x
  rw [F.map_comp, comparison_enumeration, F.map_comp, cut_enumeration, F.map_tensor, F.map_id,
    TensorObjects.none_enumeration, F.right_inv]
  simp_rw [step_inl]

lemma comparison_lu (X : ChamberFamily) :
    comparison A (.inr .none X) ≫ (cut A .none X).hom ≫
      ((unitIso A).hom ⊗ₘ 𝟙 _) = (λ_ _).inv := by
  apply TensorObjects.ext; intro F x
  rw [F.map_comp, comparison_enumeration, F.map_comp, cut_enumeration, F.map_tensor, F.map_id,
    TensorObjects.none_enumeration, F.left_inv]
  simp_rw [step_inr]

lemma comparison_braid (X Y : ChamberFamily) :
    comparison A (.braid X Y) ≫ (cut A Y X).hom =
      (cut A X Y).hom ≫ (β_ _ _).hom := by
  apply TensorObjects.ext; intro F x
  have lx (i : X.ι) : step A (.braid X Y) F x (.inr i) = x (.inl i) := by
    rw [step_component A F x (.braid X Y) (.inl i) (.inr i) (by rintro (_|_) e <;> cases e; rfl)]
    exact step_inclusion A F (X := Y.pair X) (.inr i) (fun _ => x (.inl i))
  have ly (i : Y.ι) : step A (.braid X Y) F x (.inl i) = x (.inr i) := by
    rw [step_component A F x (.braid X Y) (.inr i) (.inl i) (by rintro (_|_) e <;> cases e; rfl)]
    exact step_inclusion A F (X := Y.pair X) (.inl i) (fun _ => x (.inr i))
  rw [F.map_comp, comparison_enumeration, cut_enumeration, F.map_comp, cut_enumeration, F.flip]
  simp_rw [lx, ly]

lemma comparison_assoc (X Y Z : ChamberFamily) :
    comparison A (.assoc X Y Z) ≫ (cut A X (Y.pair Z)).hom ≫ (𝟙 _ ⊗ₘ (cut A Y Z).hom) =
      (cut A (X.pair Y) Z).hom ≫ ((cut A X Y).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom := by
  apply TensorObjects.ext; intro F x
  have lX (i : X.ι) : step A (.assoc X Y Z) F x (.inl i) = x (.inl (.inl i)) := by
    rw [step_component A F x (.assoc X Y Z) (.inl (.inl i)) (.inl i)
      (by rintro ((_|_)|_) e <;> cases e; rfl)]
    exact step_inclusion A F (X := X.pair (Y.pair Z)) (.inl i) (fun _ => x (.inl (.inl i)))
  have lY (i : Y.ι) : step A (.assoc X Y Z) F x (.inr (.inl i)) = x (.inl (.inr i)) := by
    rw [step_component A F x (.assoc X Y Z) (.inl (.inr i)) (.inr (.inl i))
      (by rintro ((_|_)|_) e <;> cases e; rfl)]
    exact step_inclusion A F (X := X.pair (Y.pair Z)) (.inr (.inl i)) (fun _ => x (.inl (.inr i)))
  have lZ (i : Z.ι) : step A (.assoc X Y Z) F x (.inr (.inr i)) = x (.inr i) := by
    rw [step_component A F x (.assoc X Y Z) (.inr i) (.inr (.inr i))
      (by rintro ((_|_)|_) e <;> cases e; rfl)]
    exact step_inclusion A F (X := X.pair (Y.pair Z)) (.inr (.inr i)) (fun _ => x (.inr i))
  rw [F.map_comp, comparison_enumeration, F.map_comp, cut_enumeration, F.map_tensor, F.map_id,
      cut_enumeration,
    F.map_comp, cut_enumeration, F.map_comp, F.map_tensor, F.map_id, cut_enumeration, F.assoc]
  simp_rw [lX, lY, lZ]

variable {Q : Topology.Prism}

abbrev pull (X : ChamberFamily) (r : Q ⟶ P) : realizationP A P X ⟶ realizationP A Q X :=
  TensorObjects.map (fun i => A.pull (colors h P X i) r)

lemma pull_comp {T : Topology.Prism} (X : ChamberFamily) (r : Q ⟶ P) (s : T ⟶ Q) :
    pull A X (s ≫ r) = pull A X r ≫ pull A X s := by
  unfold pull
  simp_rw [A.pull_comp]; exact TensorObjects.map_comp ..

lemma comparison_at (a : PP f) (t : P) :
    comparisonP A a ≫ pull A Y (Topology.Prism.const Topology.Prism.unit t) =
      pull A X (Topology.Prism.const Topology.Prism.unit t) ≫ comparison A (f t) := by
  apply TensorObjects.ext; intro F x
  rw [F.map_comp, comparisonP_enumeration, TensorObjects.map_enumeration, F.map_comp,
      TensorObjects.map_enumeration, comparison_enumeration]
  apply congrArg
  funext j
  rw [step_eq, cast_expression h a]
  exact (A.partialAction_pull (outputOperation h a j) (Topology.Prism.const Topology.Prism.unit
        t)).evalLabels F x

abbrev canonical (P : Topology.Prism) (X : ChamberFamily) : (realizationP A P X).Obj :=
  TensorObjects.enumeration _ MarkedDG.objectLabels (emptyColor h P X)

lemma canonical_comparisonP (a : PP f) :
    (comparisonP A a).obj (canonical A P X) = canonical A P Y := by
  refine (comparisonP_enumeration A MarkedDG.objectLabels a (emptyColor h P X)).trans
    (congrArg _ ?_)
  funext j
  exact (A.partialAction_evaluate ..).trans (say_emptyColor ..)

lemma canonical_pull (r : Q ⟶ P) :
    (pull A X r).obj (canonical A P X) = canonical A Q X := by
  refine (TensorObjects.map_enumeration (fun i => A.pull (colors h P X i) r) MarkedDG.objectLabels
      (emptyColor h P X)).trans (congrArg _ ?_)
  funext i
  exact A.pull_obj ..

lemma canonical_void :
    (unitIso A).hom.obj (canonical A Topology.Prism.unit .none) = () :=
  rfl

lemma canonical_singleComponent (M : Manifold.Collars.CollaredPiece 2) :
    (singleComponent A M).hom.obj (canonical A Topology.Prism.unit (.one M)) = vacuumLabel .. :=
  singleComponent_enumeration A MarkedDG.objectLabels (emptyColor h Topology.Prism.unit (.one M))

lemma canonical_cut (X Y : ChamberFamily) :
    (cut A X Y).hom.obj (canonical A Topology.Prism.unit (X.pair Y)) =
      (canonical A Topology.Prism.unit X, canonical A Topology.Prism.unit Y) :=
  cut_enumeration A MarkedDG.objectLabels (emptyColor h Topology.Prism.unit _)

end

end OAI.Geometry.Skein.VacuumPlacement.Realization

namespace OAI.Geometry.Skein.VacuumPlacement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open Function
open EnhancedSewing SpatialAlgebra ExoticSphere.Holonomy PhasedTangle OAI.CategoryTheory.DG
open Placement

variable {h : PhaseMode} {X Y : ChamberFamily}

namespace Realization

variable {n m : ℕ} {x : Fin n → Manifold.Collars.CollaredPiece 2}
  {y : Fin m → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra.Index

abbrev context (h : PhaseMode) (x : Fin n → Manifold.Collars.CollaredPiece 2) :
    Index (allSignatures h) :=
  atCell ⟨n, pointRow h (.ofFamily x)⟩

def operationMap (h : PhaseMode) (p : Placement (.ofFamily x) (.ofFamily y)) :
    context h x ⟶ context h y :=
  event (𝟙 _) _ (gap h p)

lemma active (h : PhaseMode) (p : Placement (.ofFamily x) (.ofFamily y)) :
    Active (operationMap h p) :=
  (active_iff _).mpr fun i => ⟨_, (used_expression h p i _).mpr rfl⟩

lemma covers (h : PhaseMode) {p : Placement (.ofFamily x) (.ofFamily y)} (c : p.Surjective) :
    Covers (operationMap h p) Topology.Prism.unit.point where
  occupied _ := ⟨decoratedTangle emptyTangle⟩
  total j z := by
    obtain ⟨⟨i, w⟩, e⟩ := c ⟨j, z⟩
    have r : p.route i = j := congrArg Sigma.fst e
    subst j
    exact ⟨⟨i, (used_expression h p i _).mpr rfl⟩, w, by have := sigma_mk_injective e; exact this⟩

universe w

variable {A : SpatialAlgebra.Algebra (allSignatures h)}
  {G : SplitDiagram (Index (allSignatures h)) MarkedDG}

def contextIso (r : AlgebraIdentification A G) (x : Fin n → Manifold.Collars.CollaredPiece 2) :
    realization A (.ofFamily x) ≅ G.obj (context h x) :=
  asIso (r.table (context h x)).hom

lemma via_contextIso (r : AlgebraIdentification A G) {F : LaxLabels.{w} MarkedDG}
    (b : SectionLabels G F (context h x)) :
    F.map (contextIso r x).hom (TensorObjects.enumeration _ F (r.sectionComponentLabels b)) = b.value :=
  r.table_eval b

lemma step_operationMap (r : AlgebraIdentification A G) {F : LaxLabels.{w} MarkedDG}
    (b : SectionLabels G F (context h x)) (p : Placement (.ofFamily x) (.ofFamily y)) :
    r.sectionComponentLabels (b.push (operationMap h p)) = Realization.step A p F (r.sectionComponentLabels b) := by
  funext j
  rw [r.go, step_eq]
  have : ∀ i, F.map (A.pull _ (𝟙 _)) (r.sectionComponentLabels b i) = r.sectionComponentLabels b i := by
    intro i; rw [A.pull_id, F.map_id]
  exact congrArg ((A.partialAction _).evalLabels F) (funext this)

lemma operationMap_contextIso (r : AlgebraIdentification A G)
    (p : Placement (.ofFamily x) (.ofFamily y)) :
    comparison A p ≫ (contextIso r y).hom = (contextIso r x).hom ≫ G.map (active h p) := by
  apply TensorObjects.ext; intro F z
  obtain ⟨b, e⟩ := (r.sectionComponentLabels_bijective (context h x) F).surjective z
  subst z
  rw [F.map_comp, comparison_enumeration, ← step_operationMap, via_contextIso,
      SectionLabels.push_value,
    F.map_comp, via_contextIso, SectionLabels.active_value]

variable {F : GlobalDiagram h}

lemma surjective_fin (s : IsLocal F) (k : CoverGeneratedLocal F)
    {p : Placement (.ofFamily x) (.ofFamily y)} (c : p.Surjective) :
    MarkedDG.DKEquivalence (comparison s.algebra p) := by
  apply (MarkedDG.dk_of_iso (contextIso s.algebraIdentification y).hom).of_comp_left
  rw [operationMap_contextIso]
  exact (MarkedDG.dk_of_iso _).comp
    ((MarkedDG.dk_strict _).mpr ((k.labelledDiagram s) _ (covers h c)))

end Realization

namespace Placement

lemma has_list (X : ChamberFamily) :
    ∃ n, ∃ x : Fin n → Manifold.Collars.CollaredPiece 2, ∃ p : Placement (.ofFamily x) X,
      ∃ q : Placement X (.ofFamily x),
      p.seq q = .id _ ∧ q.seq p = .id _ := by
  obtain ⟨n, ⟨r⟩⟩ := Finite.exists_equiv_fin X.ι
  let f := r.symm
  let Y := ChamberFamily.ofFamily (X.chamber ∘ f)
  have lift (i : X.ι) :
      ∃ l : Component (X.chamber i) Y, ∀ j, ∀ e : f j = i,
        (e ▸ (⟨j, .refl _⟩ : Component (X.chamber (f j)) Y) : Component (X.chamber i) Y) = l := by
    obtain ⟨j, rfl⟩ := f.surjective i
    exact ⟨⟨j, .refl _⟩, fun k e => by cases f.injective e; rfl⟩
  choose l g using lift
  have ok (j) : l (f j) = ⟨j, .refl _⟩ := (g _ j rfl).symm
  let p := of_inj X f f.injective
  let q : Placement X Y := ⟨l, by
    have h (z : X.TotalSpace) : p.pt ((l z.1).pt z.2) = z := by
      obtain ⟨i, w⟩ := z
      obtain ⟨j, rfl⟩ := f.surjective i
      dsimp only
      rw [ok]; rfl
    exact LeftInverse.injective h⟩
  refine ⟨_, _, p, q, ext (fun j => ?_), ext (fun i => ?_)⟩
  · exact ok j
  · obtain ⟨j, rfl⟩ := f.surjective i
    dsimp [seq, route, place, q]
    rw [ok]; rfl

lemma surjective_of_left {p : Placement X Y} {q : Placement Y X} (e : p.seq q = .id _) :
    q.Surjective :=
  fun z => ⟨p.pt z, congrArg (fun f => f.pt z) e⟩

end Placement

namespace Realization

variable {F : GlobalDiagram h}

lemma comparison_iso (A : SpatialAlgebra.Algebra (allSignatures h)) {p : Placement X Y}
    {q : Placement Y X}
    (e : p.seq q = .id _) (f : q.seq p = .id _) : IsIso (comparison A p) :=
  ⟨⟨comparison A
        q, by rw [← comparison_seq, e, comparison_id], by rw [← comparison_seq, f, comparison_id]⟩⟩

lemma surjective (s : IsLocal F) (k : CoverGeneratedLocal F) {p : Placement X Y}
    (c : p.Surjective) :
    MarkedDG.DKEquivalence (comparison s.algebra p) := by
  obtain ⟨n, x, l, l', e, e'⟩ := has_list X
  obtain ⟨m, y, r', r, f', f⟩ := has_list Y
  have L := comparison_iso s.algebra e e'
  have := comparison_iso s.algebra f f'
  apply (MarkedDG.dk_of_iso (comparison s.algebra l)).of_comp_right
  apply (MarkedDG.dk_of_iso (comparison s.algebra r)).of_comp_left
  rw [← comparison_seq, ← comparison_seq]
  exact surjective_fin s k (((surjective_of_left e').seq c).seq (surjective_of_left f'))

lemma monoidalPropertyDK :
    MonoidalProperty (fun {_X _Y : MarkedDG} f => MarkedDG.DKEquivalence f) :=
  ⟨MarkedDG.dk_of_iso, MarkedDG.DKEquivalence.comp, MarkedDG.DKEquivalence.tensor⟩

lemma dk_pull (s : IsLocal F) (X : ChamberFamily) {P Q : Topology.Prism} (r : Q ⟶ P) :
    MarkedDG.DKEquivalence (pull s.algebra X r) :=
  TensorObjects.map_preservesProperty _ monoidalPropertyDK (fun _ => s.enhancedFamily_pull ..)

end Realization

end

end OAI.Geometry.Skein.VacuumPlacement
