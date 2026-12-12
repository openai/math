import OAI.CategoryTheory.BigradedDG.Morita.TensorMorphismClasses
import OAI.CategoryTheory.DG.DerivedBimodule.Localization
import OAI.Geometry.ExoticSphere.HorizontalDescent.IncidenceCorners
import OAI.Geometry.ExoticSphere.HorizontalDescent.RestorationBars
import OAI.Geometry.ExoticSphere.RestorationSquare.RestorationDiagram

/-!
The incidence bars induce the restoration comparison with its vertex markings and compatibility
along individual slots.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace HorizontalDescent.IncidenceBars

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG hiding HasSlots.Slot Seam live
open BigradedTrace TileDiagram SlotAction
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Incidence
open RestorationSquare
open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
open OAI.CategoryTheory.HorizontalBar (unitMap)

section Tensor

variable {A B C D : Morita.DGAlgebra}

lemma algebraClass_inLeft (A B : Morita.DGAlgebra) :
    DerivedBimodule.quasiFunctorClass (ho (CategoryTheory.HorizontalBar.inLeft A B)) =
      (Morita.includeLeft A B).algebraClass := by
  have e :
      CategoryTheory.HorizontalBar.inLeft A B = Morita.DGAlgebra.atObj (A.leftFactor B ()) () := by
    refine Morita.DGAlgebra.hom_ext (fun x => (congrArg (Tensor.map A.complex.id
            (Morita.DGAlgebra.chainMap (unitMap B)))
      (CategoryTheory.DGCat.TensorUnit.rightUnitor_inv A.complex x)).trans ?_)
    refine (Tensor.map_prod A.complex.id (Morita.DGAlgebra.chainMap (unitMap B)) x
      ((𝟙_ Morita.DGAlgebra).id ())).trans ?_
    exact congrArg ((product A.complex B.complex).e x) ((unitMap B).map_unit ())
  rw [e]
  exact DerivedBimodule.quasiFunctorClass_ho _

lemma algebraClass_inRight (A B : Morita.DGAlgebra) :
    DerivedBimodule.quasiFunctorClass (ho (CategoryTheory.HorizontalBar.inRight A B)) =
      (Morita.includeRight A B).algebraClass := by
  have e :
      CategoryTheory.HorizontalBar.inRight A B = Morita.DGAlgebra.atObj (A.rightFactor B ())
        () := by
    refine Morita.DGAlgebra.hom_ext (fun y => (Tensor.map_prod (Morita.DGAlgebra.chainMap
            (unitMap A)) B.complex.id
      ((𝟙_ Morita.DGAlgebra).id ()) y).trans ?_)
    exact congrArg (fun x => (product A.complex B.complex).e x y) ((unitMap A).map_unit ())
  rw [e]
  exact DerivedBimodule.quasiFunctorClass_ho _

lemma localizes_prod {X : Set (Morita.AlgebraCohomology A)} {Y : Set (Morita.AlgebraCohomology B)}
    {f : Morita.AlgebraMorphismClass A C} {g : Morita.AlgebraMorphismClass B D} (u : Localizes f X)
      (v : Localizes g Y) :
    Localizes (f.tensor g) (Morita.TensorFractions.factors X Y) :=
  localizes_iff.mpr (u.loc.tensor v.loc)

lemma localizes_tensor {X : Set (Morita.AlgebraCohomology A)} {Y : Set (Morita.AlgebraCohomology B)}
    {f : A ⟶ C} {g : B ⟶ D} (u : Localizes (DerivedBimodule.quasiFunctorClass (ho f)) X)
      (v : Localizes (DerivedBimodule.quasiFunctorClass (ho g)) Y) :
    Localizes (DerivedBimodule.quasiFunctorClass (ho (f ⊗ₘ g)))
      (Morita.TensorFractions.factors X Y) := by
  rw [DerivedBimodule.quasiFunctorClass_ho, ofFunctor_tensor,
      ← DerivedBimodule.quasiFunctorClass_ho, ← DerivedBimodule.quasiFunctorClass_ho]
  exact localizes_prod u v

lemma localizes_iso {f : Morita.AlgebraMorphismClass A B} (i : f.IsIso) : Localizes f ∅ where
  denominators := ⟨by simp, by simp⟩
  unit _ h := h.elim
  kernelCriterion x h := ⟨1, one_mem _, by rw [one_mul]; exact i.algebraMap_bijective.1 (h.trans (map_zero _).symm)⟩
  fractions y := by
    obtain ⟨x, rfl⟩ := i.algebraMap_bijective.2 y
    exact ⟨1, one_mem _, x, by rw [map_one, one_mul]⟩

end Tensor

/-! ## Atom splitting -/

lemma cell_finite {C : Type} (x : ContextPresentation C) : Finite x.ι :=
  Finite.of_equiv _ x.key.symm

noncomputable abbrev withoutCell {C : Type} (x : ContextPresentation C) (i : x.ι) :
    ContextPresentation C :=
  letI := cell_finite x
  ContextPresentation.any (fun j : {j // j ≠ i} => x.color j.val)

lemma withoutCell_smaller {C : Type} (x : ContextPresentation C) (i : x.ι) :
    Nat.card (withoutCell x i).ι < Nat.card x.ι := by
  classical
  let := cell_finite x
  let := Fintype.ofFinite x.ι
  change Nat.card {j // j ≠ i} < _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (x := i) (by simp)

noncomputable def splitCell {C : Type} (x : ContextPresentation C) (i : x.ι) :
    CategoryTheory.HorizontalBar.ContextPartition x (.atom (x.color i)) (withoutCell x i) where
  left := .single x i
  right := ⟨Subtype.val, Subtype.val_injective, fun _ => rfl⟩
  covers := by
    change Set.range (@Subtype.val _ (fun j => j ≠ i)) =
      (Set.range (fun _ : Unit => i))ᶜ
    ext
    simp [eq_comm]

section General

variable {σ : Bool} {v : Set Seam} {A B : VertexColor σ v → Morita.DGAlgebra}

noncomputable def enters (J : LabeledDiagram A) (x : ContextPresentation (VertexColor σ v))
    (i : x.ι) :
    DerivedHom (A (x.color i)) (J.diagram.obj x.ctx) :=
  inv (J.label (x.color i)) ≫ ho ((CategoryTheory.HorizontalBar.ContextEmbedding.single x i).send
      J.diagram)

noncomputable def splitCellIso (J : LabeledDiagram A) (x : ContextPresentation (VertexColor σ v))
    (i : x.ι) :
    Ho.of (J.diagram.obj x.ctx) ≅ Ho.of (J.diagram.obj ctx⟦x.color i⟧ ⊗
        J.diagram.obj (withoutCell x i).ctx) :=
  ((splitCell x i).weakEq J.diagram J.segal).isoHo

section

variable (J : LabeledDiagram A) (x : ContextPresentation (VertexColor σ v)) (i : x.ι)

lemma enter_first :
    DerivedBimodule.quasiFunctorClass (enters J x i) =
      (DerivedBimodule.quasiFunctorClass (inv (J.label _)) ≫ₜ
        (Morita.includeLeft _ _).algebraClass) ≫ₜ DerivedBimodule.quasiFunctorClass (splitCellIso J x i).inv := by
  rw [← algebraClass_inLeft, ← DerivedBimodule.quasiFunctorClass_comp,
      ← DerivedBimodule.quasiFunctorClass_comp]
  apply congrArg DerivedBimodule.quasiFunctorClass
  rw [Iso.eq_comp_inv]
  rw [enters, _root_.CategoryTheory.Category.assoc]
  congr 1
  exact (ho_comp _ ((splitCell x i).splitMap J.diagram)).symm.trans
    (congrArg ho ((splitCell x i).left_comp_split J.diagram))

lemma enter_last (j : (withoutCell x i).ι) :
    DerivedBimodule.quasiFunctorClass (enters J x j.val) =
      (DerivedBimodule.quasiFunctorClass (enters J (withoutCell x i) j) ≫ₜ
        (Morita.includeRight _ _).algebraClass) ≫ₜ DerivedBimodule.quasiFunctorClass (splitCellIso J x i).inv := by
  rw [← algebraClass_inRight, ← DerivedBimodule.quasiFunctorClass_comp,
      ← DerivedBimodule.quasiFunctorClass_comp]
  apply congrArg DerivedBimodule.quasiFunctorClass
  rw [Iso.eq_comp_inv, enters, enters, _root_.CategoryTheory.Category.assoc,
      _root_.CategoryTheory.Category.assoc]
  congr 1
  have h :=
    (CategoryTheory.HorizontalBar.ContextEmbedding.single (withoutCell x i) j).send_seq J.diagram
      (splitCell x i).right
  change _ = (CategoryTheory.HorizontalBar.ContextEmbedding.single x j.val).send J.diagram at h
  change _ ≫ ho ((splitCell x i).splitMap J.diagram) = _
  rw [← h, ← ho_comp, _root_.CategoryTheory.Category.assoc, (splitCell x i).right_comp_split,
      ho_comp]

theorem compatibleFamily_enter :
    CompatibleFamily (fun i => DerivedBimodule.quasiFunctorClass (enters J x i)) where
  preservesAdNilpotence j := by
    rw [enter_first]
    exact ((preservesAdNilpotence_iso (DerivedBimodule.quasiFunctorClass_iso _)).seq
        (preservesAdNilpotence_first _ _)).seq (preservesAdNilpotence_iso
        (DerivedBimodule.quasiFunctorClass_iso _))
  adj j k h := by
    rw [enter_first J x j, enter_last J x j ⟨k, h.symm⟩]
    exact (((commutingImages_pair _ _).left _).right _).post _

end

/-- All marks read through cell placements. -/
def markedClasses (J : LabeledDiagram A) (d : ∀ c, Set (Morita.AlgebraCohomology (A c)))
    (x : ContextPresentation (VertexColor σ v)) :
    Set (Morita.AlgebraCohomology (J.diagram.obj x.ctx)) :=
  {w | ∃ i, ∃ z ∈ d (x.color i), (DerivedBimodule.quasiFunctorClass (enters J x i)).algebraMap z = w}

lemma markedClasses_eq (J : LabeledDiagram A) (d : ∀ c, Set (Morita.AlgebraCohomology (A c)))
    (x : ContextPresentation (VertexColor σ v)) (i : x.ι) :
    markedClasses J d x = (DerivedBimodule.quasiFunctorClass (splitCellIso J x i).inv).algebraMap ''
      Morita.TensorFractions.factors
        ((DerivedBimodule.quasiFunctorClass (inv (J.label _))).algebraMap '' (d (x.color i)))
        (markedClasses J d (withoutCell x i)) := by
  unfold Morita.TensorFractions.factors
  rw [← ofMorphism_algebraMap, ← ofMorphism_algebraMap (Morita.includeRight _ _)]
  ext
  constructor
  · rintro ⟨j, z, h, rfl⟩
    by_cases k : j = i
    · subst j
      rw [enter_first, comp_algebraMap, comp_algebraMap]
      exact ⟨_, Or.inl ⟨_, ⟨_, h, rfl⟩, rfl⟩, rfl⟩
    · rw [enter_last J x i ⟨j, k⟩, comp_algebraMap, comp_algebraMap]
      exact ⟨_, Or.inr ⟨_, ⟨⟨j, k⟩, z, h, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, g, rfl⟩
    rcases g with ⟨_, ⟨z,h,rfl⟩, rfl⟩ | ⟨_, ⟨j,z,h,rfl⟩, rfl⟩
    · refine ⟨i, z, h, ?_⟩
      rw [enter_first, comp_algebraMap, comp_algebraMap]
      rfl
    · refine ⟨j.val, z, h, ?_⟩
      rw [enter_last J x i j, comp_algebraMap, comp_algebraMap]
      rfl

variable {J : LabeledDiagram A} {K : LabeledDiagram B}
variable (q : DiagramMap J K)

lemma empty_weakEq (x : ContextPresentation (VertexColor σ v)) (e : IsEmpty x.ι) :
    WeakEq (q.f.app x.ctx) := by
  have h : IsEmpty (OAI.CategoryTheory.DG.HasSlots.Slot x.ctx) := ⟨fun i => e.false (x.key.symm i)⟩
  rw [show q.f.app x.ctx = (J.diagram.unit h).hom ≫ (K.diagram.unit h).inv from by
    rw [Iso.eq_comp_inv]
    exact q.f.unit h]
  exact WeakEq.iso _

noncomputable def colorSide (c) :
    DerivedBimodule.ArrowIso (q.run c) (ho (q.f.app (ContextPresentation.atom c).ctx)) where
  left := (asIso (J.label c)).symm
  right := (asIso (K.label c)).symm
  comm := by
    change _ ≫ inv (K.label c) = _
    rw [DiagramMap.run, _root_.CategoryTheory.Category.assoc, _root_.CategoryTheory.Category.assoc,
        IsIso.hom_inv_id, _root_.CategoryTheory.Category.comp_id]
    rfl

noncomputable def splitSide (x : ContextPresentation (VertexColor σ v)) (i : x.ι) :
    DerivedBimodule.ArrowIso (ho (q.f.app x.ctx))
      (ho (q.f.app ctx⟦x.color i⟧ ⊗ₘ q.f.app (withoutCell x i).ctx)) where
  left := splitCellIso J x i
  right := splitCellIso K x i
  comm := by
    change _ ≫ ho ((splitCell x i).splitMap K.diagram) = ho ((splitCell x i).splitMap J.diagram) ≫ _
    rw [← ho_comp, ← ho_comp]
    exact congrArg ho (q.f.fork (splitCell x i).complementary)

theorem localizes_folio (fr : Morita.FractionCalculus)
    (d : ∀ c, Set (Morita.AlgebraCohomology (A c)))
    (m : ∀ c, Localizes (DerivedBimodule.quasiFunctorClass (q.run c)) (d c))
    (x : ContextPresentation (VertexColor σ v)) :
    Localizes (DerivedBimodule.quasiFunctorClass (ho (q.f.app x.ctx))) (markedClasses J d x) := by
  induction h : Nat.card x.ι using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rcases isEmpty_or_nonempty x.ι with e | ⟨⟨i⟩⟩
    · rw [Set.eq_empty_of_forall_notMem (s := markedClasses J d x) (by rintro _ ⟨j, _⟩; exact e.false j)]
      exact localizes_iso (DerivedBimodule.quasiFunctorClass_iso (empty_weakEq q x e).isoHo.hom)
    · have l := (colorSide q (x.color i)).localizesEnd fr (m _)
      have r := ih _ ((withoutCell_smaller x i).trans_eq h) (withoutCell x i) rfl
      rw [markedClasses_eq J d x i]
      exact (splitSide q x i).symm.localizesEnd fr (localizes_tensor l r)

end General

/-! ## Vertex placement in `vertexRealization` -/

open OAI.CategoryTheory.DG.SimplicialTotal

variable {A B : SignedColor → Morita.DGAlgebra} (J : LabeledDiagram A) (b : Bool)

def PreservesAdNilpotenceOnRealization : Prop :=
  ∀ {A : Morita.DGAlgebra} {X : SimplexOp ⥤ Morita.DGAlgebra}
    (f : (Functor.const SimplexOp).obj A ⟶ X)
    (x : Morita.AlgebraCohomology A) (_ : EvenDiagonal x)
    (_ : ∀ i, AdNilpotentDiagonal ((DerivedBimodule.quasiFunctorClass (ho (f.app i))).algebraMap
          x)),
    AdNilpotentDiagonal ((DerivedBimodule.quasiFunctorClass (ho (inv (constantAugAlg.app A) ≫
            realizeAlg.map f))).algebraMap x)

lemma vertexMap_eq (i : SlotAction.live b) :
    DerivedBimodule.quasiFunctorClass (vertexMap J b i) =
      DerivedBimodule.quasiFunctorClass (enters J (tileContext (vertexTile b 0))
          (.site i.val i.property)) ≫ₜ
      DerivedBimodule.quasiFunctorClass (ho (includeZero (vertexBar J b))) := by
  rw [← DerivedBimodule.quasiFunctorClass_comp, vertexMap, enters, ho_comp,
      _root_.CategoryTheory.Category.assoc]
  rfl

lemma enter_fromDegreeZero (i : SlotAction.live b) (u : SimplexOp) :
    DerivedBimodule.quasiFunctorClass (enters J (tileContext (vertexTile b 0))
        (.site i.val i.property)) ≫ₜ
      DerivedBimodule.quasiFunctorClass (ho ((fromDegreeZero (vertexBar J b)).app u)) =
      DerivedBimodule.quasiFunctorClass (enters J (tileContext (vertexTile b u.unop.len))
          (.site i.val i.property)) := by
  rw [← DerivedBimodule.quasiFunctorClass_comp, enters, enters,
      _root_.CategoryTheory.Category.assoc, ← ho_comp]
  change DerivedBimodule.quasiFunctorClass (inv (J.label (vertex i)) ≫
      ho (vertexEntry J b i 0 ≫ (vertexBar J b).map (fromZero u))) = _
  erw [vertexEntry_map J b i (fromZero u)]
  rfl

theorem compatibleFamily_vertexMap (w : PreservesAdNilpotenceOnRealization) :
    CompatibleFamily (fun i => DerivedBimodule.quasiFunctorClass (vertexMap J b i)) where
  preservesAdNilpotence i x hx := by
    rw [vertexMap_eq, comp_algebraMap]
    apply w (fromDegreeZero (vertexBar J b)) _ (hx.1.map _)
    intro u
    erw [← comp_algebraMap, enter_fromDegreeZero J b i u]
    exact (compatibleFamily_enter J _).preservesAdNilpotence _ _ hx
  adj i j h := by
    rw [vertexMap_eq, vertexMap_eq]
    exact ((compatibleFamily_enter J _).adj _ _ (fun e => h
          (Subtype.ext (Cell.site.inj (x := vertexTile b 0) e)))).post _

def vertexDenominators (d : ∀ c, Set (Morita.AlgebraCohomology (A c))) :
    Set (Morita.AlgebraCohomology (vertexRealization J b)) :=
  {w | ∃ i : SlotAction.live b, ∃ z ∈ d (vertex i.val), (DerivedBimodule.quasiFunctorClass (vertexMap J b i)).algebraMap z = w}

lemma admissibleDenominators_vertexDenominators (w : PreservesAdNilpotenceOnRealization)
    (d : ∀ c, Set (Morita.AlgebraCohomology (A c)))
    (m : ∀ c, Denominators (d c)) : Denominators (vertexDenominators J b d) where
  adLocallyNilpotent := by
    rintro _ ⟨i, x, h, rfl⟩
    exact (compatibleFamily_vertexMap J b w).preservesAdNilpotence _ _
      ((m _).adLocallyNilpotent x h)
  comm := by
    rintro _ _ ⟨i, x, h, rfl⟩ ⟨j, y, g, rfl⟩
    by_cases e : i = j
    · subst j
      exact ((m _).comm x y h g).map _
    exact (compatibleFamily_vertexMap J b w).adj _ _ e x y ((m _).adLocallyNilpotent x h).1
      ((m _).adLocallyNilpotent y g).1

lemma homologyMap_comp {A B C : Morita.DGAlgebra} {f : Morita.AlgebraMorphismClass A B}
    {g : Morita.AlgebraMorphismClass B C} {h : Morita.AlgebraMorphismClass A C}
    (e : f ≫ₜ g = h) (x) : h.algebraMap x = g.algebraMap (f.algebraMap x) := by
  rw [← e, comp_algebraMap]

attribute [local irreducible] OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.algebraMap

lemma includeZero_markedClasses (d : ∀ c, Set (Morita.AlgebraCohomology (A c))) :
    (DerivedBimodule.quasiFunctorClass (ho (includeZero (vertexBar J b)))).algebraMap ''
      (markedClasses J d (tileContext (vertexTile b 0))) =
      vertexDenominators J b d := by
  ext
  constructor
  · rintro ⟨_, ⟨c, x, h, rfl⟩, rfl⟩
    obtain ⟨i, rfl⟩ := CornerComparison.vertexEmbedding_surj b c
    exact ⟨i, x, h, homologyMap_comp (vertexMap_eq J b i).symm x⟩
  · rintro ⟨i, x, h, rfl⟩
    exact ⟨_, ⟨.site i.val i.property, x, h, rfl⟩,
        (homologyMap_comp (vertexMap_eq J b i).symm x).symm⟩

lemma enter_mergeBoundary (s : Slot) (n) (h : n < (boundaryTile b 0).width s) :
    DerivedBimodule.quasiFunctorClass (enters J (tileContext (boundaryTile b 0)) (.row s n h)) ≫ₜ
      DerivedBimodule.quasiFunctorClass (ho (act J (mergeBoundary b 0))) =
      DerivedBimodule.quasiFunctorClass (enters J (tileContext slotTile)
          (.row s 0 Nat.zero_lt_one)) := by
  have w := (mergeBoundary b 0).admissible s
  have L : (mergeBoundary b 0).rowMap s 0 ≤ n := by
    rw [w.start (by simp [slotTile])]
    exact Nat.zero_le _
  have R : n < (mergeBoundary b 0).rowMap s (0+1) := by
    change n < (mergeBoundary b 0).rowMap s (slotTile.width s)
    rwa [w.finish (by simp [slotTile])]
  rw [← DerivedBimodule.quasiFunctorClass_comp, enters, enters,
      _root_.CategoryTheory.Category.assoc, ← ho_comp]
  exact congrArg (fun f => DerivedBimodule.quasiFunctorClass (inv (J.label .band) ≫ ho f))
    ((evaluation J).map_rowInclusion_interior (mergeBoundary b 0) (admissible J _) h Nat.zero_lt_one L R)

lemma mergeBoundary_markedClasses (d : ∀ c, Set (Morita.AlgebraCohomology (A c))) :
    (DerivedBimodule.quasiFunctorClass (ho (act J (mergeBoundary b 0)))).algebraMap ''
      (markedClasses J d (tileContext (boundaryTile b 0))) =
      markedClasses J d (tileContext slotTile) := by
  ext
  constructor
  · rintro ⟨_, ⟨c, x, h, rfl⟩, rfl⟩
    rcases c with ⟨_,f⟩|⟨s,n,k⟩
    · cases f
    · exact ⟨.row s 0 Nat.zero_lt_one, x, h,
        homologyMap_comp (enter_mergeBoundary J b s n k) x⟩
  · rintro ⟨c, x, h, rfl⟩
    obtain ⟨s, rfl⟩ := CornerComparison.slotEmbedding_surj c
    refine ⟨_, ⟨.row s 0 (CornerComparison.wide₀ b s), x, h, rfl⟩, ?_⟩
    exact (homologyMap_comp (enter_mergeBoundary J b s 0 (CornerComparison.wide₀ b s)) x).symm

variable {J} {K : LabeledDiagram B}

theorem localizes_tot [DerivedBimodule.HasCofModel Morita.DGAlgebra] (q : DiagramMap J K)
    (l : DerivedRealizationBaseChange) (w : PreservesAdNilpotenceOnRealization)
      (fr : Morita.FractionCalculus)
    (d : ∀ c, Set (Morita.AlgebraCohomology (A c))) (m : ∀ c,
        Localizes (DerivedBimodule.quasiFunctorClass (q.run c)) (d c)) :
    Localizes (DerivedBimodule.quasiFunctorClass (ho (shiftTot b q)))
      (vertexDenominators J b d) := by
  have e (x) :
      Localizes (DerivedBimodule.quasiFunctorClass (ho (shift q x)))
        (markedClasses J d (tileContext x)) :=
    localizes_folio q fr d m _
  have p : DerivedBimodule.TwoSidedBaseChange (shift_act q (mergeBoundary b 0)) := by
    refine DerivedBimodule.TwoSidedBaseChange.localizesEnd fr _ (e _) ?_
    rw [mergeBoundary_markedClasses]
    exact e _
  have a := adjoinEndpoints_north b q l p
  have pane := (DerivedBimodule.DerivedBaseChange.strict a.flip).quasiFunctor_square_comm
  rw [← includeZero_markedClasses]
  exact (e _).across fr pane (by
    rw [includeZero_markedClasses]
    exact admissibleDenominators_vertexDenominators J b w d (fun c => (m c).denominators))

end HorizontalDescent.IncidenceBars

namespace HorizontalDescent.IncidenceBars

open _root_.CategoryTheory Category
open Decomposition Skein.EnhancedSewing Charge.Collar AnnularWords BigradedTrace SlotAction
  JetBounds
open OAI.Algebra.BigradedComplex Incidence Manifold.TorusGluing
open OAI.CategoryTheory.DG hiding HasSlots.Slot Seam live
open RestorationSquare
open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

attribute [local irreducible] OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.algebraMap

variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {r : CylinderOps}
  {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
  {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H r pin P} {O : WestComplement P}
  {w : Slot → Sweep.TorusCollar M x.positiveBoundary}
variable {k : GenericLocalization F} {N : OmissionDiagram F O w}
variable (T : InterpretedAction k N)

section

variable (l : DerivedRealizationBaseChange) (h : T.algebraAction.BC)

lemma vertexMap_comp_comparison_class (b : Bool) (i : SlotAction.live b) :
    DerivedBimodule.quasiFunctorClass (vertexMap T.algebraAction.vertexAlgebras b i) ≫ₜ
      DerivedBimodule.quasiFunctorClass (comparison b T.algebraAction) =
      (InterpretedAction.view N b i).algebraClass := by
  rw [← DerivedBimodule.quasiFunctorClass_comp, comparison_vertexMap]
  exact (T.vertices b i).symm

include l h in
lemma compatibleFamily_view (k₀ : PreservesAdNilpotenceOnRealization) (b : Bool) :
    CompatibleFamily (fun i => (InterpretedAction.view N b i).algebraClass) := by
  rw [← funext (vertexMap_comp_comparison_class T b)]
  have := comparison_iso b T.algebraAction l h
  exact (compatibleFamily_vertexMap _ b k₀).post (preservesAdNilpotence_iso
      (DerivedBimodule.quasiFunctorClass_iso _))

lemma compatibleLegs_of_compatibleFamily {Y : Manifold.Collars.CollaredPiece 2}
    {u : Slot → Sweep.TorusCollar M (nil .lifted Y)}
    {L : Set Incidence.Seam} {N : SewingData F u L}
    (p : CompatibleFamily (fun i : L => (N.v i.val i.property).algebraClass)) :
    CompatibleLegs N where
  preservesAdNilpotence i hi := p.preservesAdNilpotence ⟨i, hi⟩
  adj i hi j hj n := p.adj ⟨i, hi⟩ ⟨j, hj⟩ (fun e => n (congrArg Subtype.val e))

include l h in
theorem compatibleLegs (k₀ : PreservesAdNilpotenceOnRealization) :
    CompatibleLegs N.full ∧ CompatibleLegs N.omitted :=
  ⟨compatibleLegs_of_compatibleFamily (compatibleFamily_view T l h k₀ true),
   compatibleLegs_of_compatibleFamily (compatibleFamily_view T l h k₀ false)⟩

end

variable {j : SlotEstimate F.annular.algebra} {d : InvertFirstJet j}
  {l : CategoryTheory.BigradedDG.Morita.JetLocalizations}
variable {g : VertexCharts F j l} {s : PantsLocalizations g d}

def colorDenominators (F : CollarData H r pin P) (j : SlotEstimate F.annular.algebra) :
    ∀ c : SignedColor, Set (CategoryTheory.BigradedDG.Morita.AlgebraCohomology (genericTargets F c))
  | .band => {j.first}
  | .vertex i _ => Set.range fun a => ((F.v i).leg a).ring j.first

variable (wh : AxisComparison.CompatibleActions F.annular.turn d)

include wh in
lemma fixed_first (v : TorusMatrix) :
    (F.annular.turn v).ring j.first = j.first := by
  change (F.annular.turn v).ring (j.slotMap.ring j.generators.linearTerm) = _
  rw [← CategoryTheory.BigradedDG.Morita.algebraMap_eq_of_equivalent (wh.base_turn v).some,
      ← CategoryTheory.BigradedDG.Morita.comp_algebraMap,
    CategoryTheory.BigradedDG.Morita.algebraMap_eq_of_equivalent (wh.original.fixed v).some]
  rfl

section

variable {Y : Manifold.Collars.CollaredPiece 2} {u : Slot → Sweep.TorusCollar M (nil .lifted Y)}
  {L : Set Incidence.Seam} (Q : SewingData F u L)

include wh in
lemma at_leg (i : Incidence.Seam) (hi : i ∈ L) (a : Decomposition.IncidentSlots i) :
    (Q.slot a.val).ring j.first =
      (Q.v i hi).algebraClass.algebraMap (((F.v i).leg a).ring j.first) := by
  rw [ofMorphism_algebraMap]
  rcases a with ⟨a, h⟩
  change (Q.slot a).ring _ = _
  rcases h with e | e
  · subst i
    rw [CategoryTheory.BigradedDG.Morita.algebraMap_eq_of_equivalent (Q.low a hi).some,
        CategoryTheory.BigradedDG.Morita.comp_algebraMap]
  · subst i
    rw [CategoryTheory.BigradedDG.Morita.algebraMap_eq_of_equivalent (Q.high a hi).some,
        CategoryTheory.BigradedDG.Morita.comp_algebraMap,
        CategoryTheory.BigradedDG.Morita.comp_algebraMap, fixed_first wh]

include wh in
lemma jetDenominators_eq (live_low : ∀ a, lo a ∈ L) :
    jetDenominators Q j = {z | ∃ i : L, ∃ x ∈ colorDenominators F j (vertex i.val),
                     (Q.v i.val i.property).algebraClass.algebraMap x = z} := by
  ext
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨lo a, live_low a⟩, _, ⟨(low a).2, rfl⟩,
      (at_leg wh Q _ _ _).symm⟩
  · rintro ⟨i, _, ⟨a, rfl⟩, rfl⟩
    exact ⟨a.val, at_leg wh Q _ _ a⟩

end

def targetDenominators (N : OmissionDiagram F O w) (j : SlotEstimate F.annular.algebra) (b : Bool) :
    Set (CategoryTheory.BigradedDG.Morita.AlgebraCohomology (InterpretedAction.targets N b)) :=
  {z | ∃ i : SlotAction.live b, ∃ x ∈ colorDenominators F j (vertex i.val),
         (InterpretedAction.view N b i).algebraClass.algebraMap x = z}

include wh in
lemma jetDenominators_full :
    jetDenominators N.full j = targetDenominators N j true :=
  jetDenominators_eq wh N.full (fun a => low_live a true)

include wh in
lemma jetDenominators_omit :
    jetDenominators N.omitted j = targetDenominators N j false :=
  jetDenominators_eq wh N.omitted (fun a => low_live a false)

lemma comparison_image (b : Bool) :
    (DerivedBimodule.quasiFunctorClass (comparison b T.algebraAction)).algebraMap ''
      vertexDenominators T.algebraAction.vertexAlgebras b (colorDenominators F j) =
      targetDenominators N j b := by
  ext
  constructor
  · rintro ⟨_, ⟨i, z, h, rfl⟩, rfl⟩
    exact ⟨i, z, h, homologyMap_comp (vertexMap_comp_comparison_class T b i) z⟩
  · rintro ⟨i, z, h, rfl⟩
    exact ⟨_, ⟨i, z, h, rfl⟩, (homologyMap_comp (vertexMap_comp_comparison_class T b i) z).symm⟩

private lemma carry_run {A B : SignedColor → CategoryTheory.BigradedDG.Morita.DGAlgebra}
    {J J' : LabeledDiagram A} {K : LabeledDiagram B}
    (e : J = J') (q : DiagramMap J K) (c) :
    DiagramMap.run (e ▸ q : DiagramMap J' K) c = q.run c := by
  subst J'; rfl

variable {wh} (t : FurtherLocalization k s wh)

noncomputable def diagramMap : DiagramMap T.algebraAction.vertexAlgebras t.labeledDiagram :=
  T.anchor.symm ▸ t.localize

lemma diagramMap_run (c) :
    (diagramMap T t).run c = t.localize.run c :=
  carry_run T.anchor.symm t.localize c

lemma diagramMap_localizes (c) :
    Localizes (DerivedBimodule.quasiFunctorClass ((diagramMap T t).run c))
      (colorDenominators F j c) := by
  rw [diagramMap_run]
  cases c with
  | band => rw [← t.slot]; exact localizes_pool d.localizedSlot
  | vertex i _ =>
    change Localizes (DerivedBimodule.quasiFunctorClass (t.localize.run (vertex i))) _
    rw [← t.vertex]
    exact localizes_pool (s.localizedVertex i)

variable (lan : DerivedRealizationBaseChange) (h : T.algebraAction.BC)
  (fl : PreservesAdNilpotenceOnRealization) (fr : CategoryTheory.BigradedDG.Morita.FractionCalculus)

noncomputable def comparisonIso (lan : DerivedRealizationBaseChange) (h : T.algebraAction.BC)
    (b : Bool) :
    Ho.of (vertexRealization T.algebraAction.vertexAlgebras b) ≅ Ho.of
      (InterpretedAction.targets N b) :=
  letI := comparison_iso b T.algebraAction lan h
  asIso (comparison b T.algebraAction)

noncomputable def localizedMap (lan : DerivedRealizationBaseChange) (h : T.algebraAction.BC)
    (b : Bool) :
    DerivedHom (InterpretedAction.targets N b) (vertexRealization t.labeledDiagram b) :=
  (comparisonIso T lan h b).inv ≫ ho (shiftTot b (diagramMap T t))

lemma comparison_localizedMap (b : Bool) :
    comparison b T.algebraAction ≫ localizedMap T t lan h b =
      ho (shiftTot b (diagramMap T t)) :=
  (comparisonIso T lan h b).hom_inv_id_assoc _

lemma localizedMap_restore :
    DerivedBimodule.quasiFunctorClass (localizedMap T t lan h false) ≫ₜ
      DerivedBimodule.quasiFunctorClass (ho (restoreTot t.labeledDiagram)) =
      N.restore.algebraClass ≫ₜ DerivedBimodule.quasiFunctorClass
        (localizedMap T t lan h true) := by
  rw [T.restoration, ← DerivedBimodule.quasiFunctorClass_comp,
      ← DerivedBimodule.quasiFunctorClass_comp]
  apply congrArg DerivedBimodule.quasiFunctorClass
  have := comparison_iso false T.algebraAction lan h
  rw [← cancel_epi (comparison false T.algebraAction), ← _root_.CategoryTheory.Category.assoc,
      comparison_localizedMap, ← ho_comp,
    ← shift_restoreTot, ← _root_.CategoryTheory.Category.assoc (comparison _ _), ← comparison_restore, _root_.CategoryTheory.Category.assoc, comparison_localizedMap, ← ho_comp]

lemma localizedMap_view (b : Bool) (i : SlotAction.live b) :
    (InterpretedAction.view N b i).algebraClass ≫ₜ DerivedBimodule.quasiFunctorClass
      (localizedMap T t lan h b) =
      (s.localizedVertex i).map.algebraClass ≫ₜ DerivedBimodule.quasiFunctorClass
        (vertexMap t.labeledDiagram b i) := by
  rw [← vertexMap_comp_comparison_class T b i, t.vertex, assoc,
      ← DerivedBimodule.quasiFunctorClass_comp, comparison_localizedMap,
    ← DerivedBimodule.quasiFunctorClass_comp, shift_vertexMap, diagramMap_run, DerivedBimodule.quasiFunctorClass_comp]

variable [DerivedBimodule.HasCofModel CategoryTheory.BigradedDG.Morita.DGAlgebra]

include fl fr in
lemma localizedMap_localizes (b : Bool) :
    Localizes (DerivedBimodule.quasiFunctorClass (localizedMap T t lan h b))
      (targetDenominators N j b) := by
  rw [← comparison_image T]
  let e : DerivedBimodule.ArrowIso (ho (shiftTot b (diagramMap T t))) (localizedMap T t lan h b) :=
    ⟨comparisonIso T lan h b, .refl _, (_root_.CategoryTheory.Category.comp_id _).trans (comparison_localizedMap T t lan h b).symm⟩
  exact e.localizesEnd fr (localizes_tot b (diagramMap T t) lan fl fr _ (diagramMap_localizes T t))

noncomputable def localizedCorners
    (T : InterpretedAction k N) (t : FurtherLocalization k s wh)
      (lan : DerivedRealizationBaseChange)
    (h : T.algebraAction.BC) (fl : PreservesAdNilpotenceOnRealization)
      (fr : CategoryTheory.BigradedDG.Morita.FractionCalculus) :
    LocalizedCorners N j where
  H2 := vertexRealization t.labeledDiagram false
  A3 := vertexRealization t.labeledDiagram true
  place := DerivedBimodule.quasiFunctorClass (ho (restoreTot t.labeledDiagram))
  omitLift := DerivedBimodule.quasiFunctorClass (localizedMap T t lan h false)
  fullLift := DerivedBimodule.quasiFunctorClass (localizedMap T t lan h true)
  omittedLocalization := (jetDenominators_omit wh).symm ▸ localizedMap_localizes T t lan h fl fr false
  fullLocalization := (jetDenominators_full wh).symm ▸ localizedMap_localizes T t lan h fl fr true
  via := localizedMap_restore T t lan h

theorem omit_vertex (i : Incidence.Seam) (hi : i ∈ includedSeams) :
    (N.omitted.v i hi).algebraClass ≫ₜ (localizedCorners T t lan h fl fr).omitLift =
      (s.localizedVertex i).map.algebraClass ≫ₜ DerivedBimodule.quasiFunctorClass
        (vertexMap t.labeledDiagram false ⟨i, hi⟩) :=
  localizedMap_view T t lan h false ⟨i, hi⟩

theorem full_vertex (i : Incidence.Seam) :
    (N.full.v i trivial).algebraClass ≫ₜ (localizedCorners T t lan h fl fr).fullLift =
      (s.localizedVertex i).map.algebraClass ≫ₜ DerivedBimodule.quasiFunctorClass
        (vertexMap t.labeledDiagram true ⟨i, trivial⟩) :=
  localizedMap_view T t lan h true ⟨i, trivial⟩

end HorizontalDescent.IncidenceBars

end

end OAI.Geometry.ExoticSphere

/-! ## Body vertices -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace HorizontalDescent.RestorationBars
open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG hiding HasSlots.Slot Seam live
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho
open OAI.CategoryTheory.DG.SimplicialTotal OAI.CategoryTheory.HorizontalBar.Realization
  OAI.CategoryTheory.HorizontalBar.BimoduleClass

attribute [local irreducible] functor

open OAI.Algebra.BigradedComplex BigradedTrace TileDiagram SlotPartition
  OAI.CategoryTheory.DG.DerivedBimodule RestorationSquare
open SlotAction (SignedColor vertex)
open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

section
open Incidence
open IncidenceBars (tileContext compatibleFamily_enter)

variable {A : SignedColor → CategoryTheory.BigradedDG.Morita.DGAlgebra} (J : LabeledDiagram A)

lemma vertexMap_preservesAdNilpotence {x : Tile} (i) (h : i ∈ x.vertices) :
    CategoryTheory.HorizontalBar.PreservesAdNilpotence (RestorationBars.vertexMap J i h) :=
  (compatibleFamily_enter J (tileContext x)).preservesAdNilpotence (.site i h)

lemma compatibleFamilyB [CategoryTheory.HorizontalBar.RealizationBaseChange] :
    CompatibleFamily (fun i : RemainingSeams => quasiFunctorClass
        (upperVertexMap J i.val i.property)) where
  preservesAdNilpotence i := by
    change CategoryTheory.HorizontalBar.PreservesAdNilpotence (upperVertexMap J i.val i.property)
    rw [upperVertexMap, RestorationBars.vertexMap, _root_.CategoryTheory.Category.assoc, ←ho_comp]
    refine (CategoryTheory.HorizontalBar.PreservesAdNilpotence.iso _).comp
      (CategoryTheory.HorizontalBar.RealizationBaseChange.preservesAdNilpotence _ (fun n => ?_))
    rw [ho_comp]
    have e := vertexMap_move J (x := upperTile 0 0 0) i.val i.property
      ((upperBarLayout.along 0 0).move (CategoryTheory.HorizontalBar.SimplexMap.ofToHom (degeneracy n)))
    have u : (upperBimoduleRow J).map (degeneracy n) = (RestorationBars.evaluation J).evaluation.run
        ((upperBarLayout.along 0 0).move (CategoryTheory.HorizontalBar.SimplexMap.ofToHom (degeneracy n))) ((RestorationBars.evaluation J).admissible _) := by
      conv => lhs; rw [←CategoryTheory.HorizontalBar.SimplexMap.toHom_of (degeneracy n)]
      exact (upperBimoduleBarMaps J).run_map _ _ _

    erw [u]
    have p := (CategoryTheory.HorizontalBar.PreservesAdNilpotence.iso (J.label (vertex i))).comp
      (vertexMap_preservesAdNilpotence J (x := upperTile n.unop.len 0 0) i.val i.property)
    rw [←e, RestorationBars.vertexMap, _root_.CategoryTheory.Category.assoc,
        IsIso.hom_inv_id_assoc] at p
    exact p
  adj i k d := by
    rw [upperVertexMap, upperVertexMap, quasiFunctorClass_comp, quasiFunctorClass_comp]
    exact ((compatibleFamily_enter J (tileContext (upperTile 0 0 0))).adj (.site i.val i.property)
      (.site k.val k.property)
      (fun e => d (Subtype.ext (Cell.site.inj e)))).post _

end

open Restoration.OmittedFactor Charge.Collar Incidence Sweep Skein.EnhancedSewing Decomposition
  AnnularWords JetBounds AxisComparison
variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps}
  {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
  {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P} {O : WestComplement P}
  {w : Slot → TorusCollar M x.positiveBoundary}
variable {r : SlotEstimate F.annular.algebra}
  {l : CategoryTheory.BigradedDG.Morita.JetLocalizations}
variable {d : InvertFirstJet r} {g : VertexCharts F r l}
variable {s : PantsLocalizations g d} {wh : TorusAction d.estimate}
variable {N : OmissionDiagram F O w}

variable {k : GenericLocalization F} {wheels : CompatibleActions F.annular.turn d}
  (t : FurtherLocalization k s wheels)

open Manifold.TorusGluing SlotAction

lemma turnedLeg_comp_class (i : Incidence.Seam) (a : Slot) (h : Incident i a) :
    d.estimate.slotMap.algebraClass ≫ₜ quasiFunctorClass (turnedLeg t.labeledDiagram i a h) =
    targetSlotMap s i ⟨a, h⟩ := by
  have l := t.leg i ⟨a, h⟩
  have r := t.turn (bridge i a * SlotTurns.identity.turn a)
  unfold Represents at l r
  rw [turnedLeg, quasiFunctorClass_comp, ←l, ←r, ←assoc, ←ofMorphism_comp,
    ofMorphism_eq.mpr (wheels.localized.fixed _)]
  rfl

lemma crossSlot_comparison (a) (h : a ∈ crossSlots) :
    d.estimate.slotMap.algebraClass ≫ₜ quasiFunctorClass (slotInclusion t.labeledDiagram .identity
        (D := crossBand.flip) a h)
      ≫ₜ quasiFunctorClass (ofBimodule (upperBimodule t.labeledDiagram)).left =
      targetSlotMap s (hi a) ⟨a, Or.inr rfl⟩ ≫ₜ quasiFunctorClass (upperVertexMap t.labeledDiagram _
          (crossSlot_hi _ h)) := by
  rw [←quasiFunctorClass_comp, crossSlot_take, quasiFunctorClass_comp, ←assoc, turnedLeg_comp_class]

lemma upperSlot_comparison (a) (h : a ∈ upperSlots) :
    targetSlotMap s (lo a) ⟨a, Or.inl rfl⟩ ≫ₜ quasiFunctorClass (upperVertexMap t.labeledDiagram _
        (upperSlot_lo _ h)) =
      targetSlotMap s (hi a) ⟨a, Or.inr rfl⟩ ≫ₜ quasiFunctorClass (upperVertexMap t.labeledDiagram _
          (upperSlot_hi _ h)) := by
  rw [←turnedLeg_comp_class t, ←turnedLeg_comp_class t, assoc, assoc, ←quasiFunctorClass_comp,
      ←quasiFunctorClass_comp, upperSlot_balance t.labeledDiagram a h]

end HorizontalDescent.RestorationBars

end

end OAI.Geometry.ExoticSphere
