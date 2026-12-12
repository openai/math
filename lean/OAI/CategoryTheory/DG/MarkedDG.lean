import OAI.CategoryTheory.BigradedDG.Morita.CorepresentablePairing
import OAI.CategoryTheory.DG.DGCat.Limits

/-!
Morphisms of marked DG categories are bimodule arrows modulo paths fixing the object map and the
distinguished classes.
-/

/-! ## Named category -/

namespace OAI.CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K L : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K} {D : Morita.IndexedCategory L}
  {f : I → J} {g : J → K} {h : K → L}

private def DG.arrowPathSetoid (A : Morita.IndexedCategory I) (B : Morita.IndexedCategory J)
    (f : I → J) :
    Setoid (Morita.QuasiFunctor A B f) where
  r F G := Nonempty (F.MarkedIso G)
  iseqv := ⟨fun _ => ⟨.mk (.refl _) (fun _ => Morita.Zigzag.refl_cohomMap _)⟩,
    by rintro _ _ ⟨p⟩; exact ⟨p.symm⟩,
    by
      rintro _ _ _ ⟨p⟩ ⟨q⟩
      exact ⟨.mk (p.eqv.trans q.eqv) (fun _ => by rw [Morita.Zigzag.trans_cohomMap,p.mark,q.mark])⟩⟩

def DG.MarkedArrowClass (A : Morita.IndexedCategory I) (B : Morita.IndexedCategory J) (f : I → J) :
    Type 1 :=
  Quotient (DG.arrowPathSetoid A B f)

def BigradedDG.Morita.QuasiFunctor.markedArrowClass (F : Morita.QuasiFunctor A B f) :
    DG.MarkedArrowClass A B f :=
  Quotient.mk _ F

namespace DG.MarkedArrowClass

lemma eq {F G : Morita.QuasiFunctor A B f} :
    F.markedArrowClass = G.markedArrowClass ↔ Nonempty (F.MarkedIso G) :=
  ⟨Quotient.exact, fun h => by apply Quotient.sound; exact h⟩

def rep (a : MarkedArrowClass A B f) : Morita.QuasiFunctor A B f := Quotient.out a

lemma rep_opClass (a : MarkedArrowClass A B f) : a.rep.markedArrowClass = a :=
  Quotient.out_eq a

@[elab_as_elim] lemma induction {motive : MarkedArrowClass A B f → Prop}
    (a : MarkedArrowClass A B f) (classOf : ∀ F, motive (Morita.QuasiFunctor.markedArrowClass F)) :
    motive a :=
  Quotient.inductionOn a classOf

def seq (a : MarkedArrowClass A B f) (b : MarkedArrowClass B C g) :
    MarkedArrowClass A C (fun i => g (f i)) :=
  Quotient.lift₂ (fun F G => (F.compose G).markedArrowClass)
    (by
      rintro F G F' G' ⟨p⟩ ⟨q⟩
      refine eq.mpr ⟨⟨(p.eqv.append _).trans (q.eqv.prepend _), ?_⟩⟩
      intro i
      dsimp only [Morita.QuasiFunctor.compose]
      rw [Morita.Zigzag.trans_cohomMap, Morita.Zigzag.append_barPairing, p.mark, Morita.Zigzag.prepend_barPairing, q.mark]) a b

lemma seq_opClass (F : Morita.QuasiFunctor A B f) (G : Morita.QuasiFunctor B C g) :
    F.markedArrowClass.seq G.markedArrowClass = (F.compose G).markedArrowClass := rfl

lemma seq_assoc (a : MarkedArrowClass A B f) (b : MarkedArrowClass B C g)
    (c : MarkedArrowClass C D h) :
    (a.seq b).seq c = a.seq (b.seq c) := by
  induction a using induction with | classOf F =>
  induction b using induction with | classOf G =>
  induction c using induction with | classOf H =>
  simp only [seq_opClass]
  symm
  rw [eq]
  refine ⟨⟨Morita.barAssociator F.bimodule G.bimodule H.bimodule, ?_⟩⟩
  intro i
  dsimp only [Morita.QuasiFunctor.compose]
  exact Morita.barAssociator_pair ..

def refl (A : Morita.IndexedCategory I) : MarkedArrowClass A A id := A.identity.markedArrowClass

lemma refl_seq (a : MarkedArrowClass A B f) : (refl A).seq a = a := by
  induction a using induction with | classOf F =>
  simp only [refl, seq_opClass]
  exact eq.mpr ⟨⟨F.bimodule.leftUnit, fun i => (F.bimodule.leftUnit_barPairing (A.diagonalUnit i)
          (F.mark i)).trans (Morita.one_leftAction _)⟩⟩

lemma seq_refl (a : MarkedArrowClass A B f) : a.seq (refl B) = a := by
  induction a using induction with | classOf F =>
  simp only [refl, seq_opClass]
  exact eq.mpr ⟨⟨F.bimodule.rightUnit, fun i => (F.bimodule.rightUnit_barPairing (F.mark i)
          (B.diagonalUnit _)).trans (Morita.rightAction_one _)⟩⟩

def map (a : MarkedArrowClass A B f) {i j : I} :
    Morita.CohomologyMap (A.homComplex i j) (B.homComplex (f i) (f j)) :=
  Quotient.lift (fun F => F.mapCohomology)
    (by rintro _ _ ⟨p⟩; exact DFunLike.ext _ _ p.map) a

lemma map_opClass (F : Morita.QuasiFunctor A B f) {i j} (x : A.cohomHom i j) :
    F.markedArrowClass.map x = F.mapCohomology x := rfl

lemma seq_map (a : MarkedArrowClass A B f) (b : MarkedArrowClass B C g) {i j} (x : A.cohomHom i j) :
    (a.seq b).map x = b.map (a.map x) := by
  induction a using induction with | classOf F =>
  induction b using induction with | classOf G =>
  simp only [seq_opClass, map_opClass]
  exact F.compose_h G x

end DG.MarkedArrowClass

structure DG.MarkedDG where
  Obj : Type
  dg : Morita.IndexedCategory Obj

abbrev BigradedDG.Morita.IndexedCategory.indexed (A : Morita.IndexedCategory I) : DG.MarkedDG := ⟨I, A⟩

abbrev DG.MarkedDG.dgCat (X : DG.MarkedDG) : DGCat := X.dg.toCategory

abbrev DGCat.DGCategory.marked (X : DG.DGCat) : DG.MarkedDG :=
  (Morita.IndexedCategory.ofCategory X).indexed

variable {W X Y Z : DG.MarkedDG}

structure DG.MarkedDG.Hom (X Y : DG.MarkedDG) where
  obj : X.Obj → Y.Obj
  cls : DG.MarkedArrowClass X.dg Y.dg obj

def DG.MarkedDG.Hom.comp (a : DG.MarkedDG.Hom X Y) (b : DG.MarkedDG.Hom Y Z) :
    DG.MarkedDG.Hom X Z :=
  ⟨b.obj ∘ a.obj, a.cls.seq b.cls⟩

instance : Category.{1} DG.MarkedDG where
  Hom := DG.MarkedDG.Hom
  id X := ⟨id, DG.MarkedArrowClass.refl X.dg⟩
  comp := DG.MarkedDG.Hom.comp
  id_comp a := congrArg (DG.MarkedDG.Hom.mk _) (DG.MarkedArrowClass.refl_seq a.cls)
  comp_id a := congrArg (DG.MarkedDG.Hom.mk _) (DG.MarkedArrowClass.seq_refl a.cls)
  assoc a b c := congrArg (DG.MarkedDG.Hom.mk _) (DG.MarkedArrowClass.seq_assoc a.cls b.cls c.cls)

@[simp] lemma DG.MarkedDG.id_obj (X : DG.MarkedDG) : (𝟙 X : X ⟶ X).obj = id := rfl

@[simp] lemma DG.MarkedDG.comp_obj (a : X ⟶ Y) (b : Y ⟶ Z) :
    (a ≫ b).obj = b.obj ∘ a.obj := rfl

/-- Underlying set of labels. -/
def DG.MarkedDG.labels : DG.MarkedDG ⥤ Type where
  obj := DG.MarkedDG.Obj
  map a := ↾a.obj

def BigradedDG.Morita.QuasiFunctor.markedMap (F : Morita.QuasiFunctor A B f) :
    A.indexed ⟶ B.indexed :=
  ⟨f, F.markedArrowClass⟩

lemma DG.MarkedDG.marked_eq {F G : Morita.QuasiFunctor A B f} :
    F.markedMap = G.markedMap ↔ Nonempty (F.MarkedIso G) := by
  change DG.MarkedDG.Hom.mk .. = DG.MarkedDG.Hom.mk .. ↔ _
  rw [DG.MarkedDG.Hom.mk.injEq, heq_eq_eq, and_iff_right rfl, DG.MarkedArrowClass.eq]

lemma DG.MarkedDG.marked_comp (F : Morita.QuasiFunctor A B f) (G : Morita.QuasiFunctor B C g) :
    (F.compose G).markedMap = F.markedMap ≫ G.markedMap := rfl

def DG.MarkedDG.Hom.rep (a : X ⟶ Y) : Morita.QuasiFunctor X.dg Y.dg a.obj := a.cls.rep

lemma DG.MarkedDG.rep_marked (a : X ⟶ Y) : a.rep.markedMap = a :=
  congrArg (DG.MarkedDG.Hom.mk _) (a.cls.rep_opClass)

@[elab_as_elim]
lemma DG.MarkedDG.induction {motive : (X ⟶ Y) → Prop} (a : X ⟶ Y)
    (named : ∀ (f : X.Obj → Y.Obj) (F : Morita.QuasiFunctor X.dg Y.dg f), motive F.markedMap) :
    motive a :=
  rep_marked a ▸ named _ a.rep

def DG.MarkedDG.Hom.map (a : X ⟶ Y) {i j : X.Obj} :
    Morita.CohomologyMap (X.dg.homComplex i j) (Y.dg.homComplex (a.obj i) (a.obj j)) :=
  a.cls.map

lemma DG.MarkedDG.marked_map (F : Morita.QuasiFunctor A B f) {i j} (x : A.cohomHom i j) :
    F.markedMap.map x = F.mapCohomology x := rfl

lemma DG.MarkedDG.id_map {i j : X.Obj} (x : X.dg.cohomHom i j) :
    (𝟙 X : X ⟶ X).map x = x :=
  ((Morita.id_cohomComp _).symm.trans (X.dg.identity.lift_mark x)).trans (Morita.cohomComp_id x)

lemma DG.MarkedDG.comp_map (a : X ⟶ Y) (b : Y ⟶ Z) {i j : X.Obj} (x : X.dg.cohomHom i j) :
    (a ≫ b).map x = b.map (a.map x) :=
  a.cls.seq_map b.cls x

lemma DG.MarkedDG.Hom.map_one (a : X ⟶ Y) (i : X.Obj) :
    a.map (X.dg.one i) = Y.dg.one (a.obj i) := by
  induction a using induction with | named _ F =>
  exact F.mapCohomology_one i

open scoped BigradedDG.Morita in
lemma DG.MarkedDG.Hom.map_mul (a : X ⟶ Y) {i j k : X.Obj} (y : X.dg.cohomHom j k)
    (x : X.dg.cohomHom i j) :
    a.map (y ⋄ x) = a.map y ⋄ a.map x := by
  induction a using induction with | named _ F =>
  exact F.mapCohomology_mul y x

/-- Quasi-fully faithful. -/
def DG.MarkedDG.QuasiFullyFaithful (a : X ⟶ Y) : Prop :=
  ∀ i j : X.Obj, Bijective (a.map (i := i) (j := j))

lemma DG.MarkedDG.QuasiFullyFaithful.comp {a : X ⟶ Y} {b : Y ⟶ Z} (ha : QuasiFullyFaithful a)
    (hb : QuasiFullyFaithful b) :
    QuasiFullyFaithful (a ≫ b) := by
  intro i j
  rw [funext (comp_map a b)]
  exact (hb _ _).comp (ha i j)

abbrev DG.toFun {X Y : DG.DGCat} (a : X ⟶ Y) :
    Morita.DGFunctor X.marked.dg Y.marked.dg := a

/-- From a strict dg functor. -/
def DG.MarkedDG.strict {X Y : DG.DGCat} (a : X ⟶ Y) : X.marked ⟶ Y.marked :=
  (Morita.toQuasiFunctor (DG.toFun a)).markedMap

lemma DG.MarkedDG.strict_obj {X Y : DG.DGCat} (a : X ⟶ Y) : (strict a).obj = a.obj := rfl

lemma DG.MarkedDG.strict_map {X Y : DG.DGCat} (a : X ⟶ Y) {i j : X.Obj}
    (x : X.marked.dg.cohomHom i j) :
    (strict a).map x = mapH (a.map i j) x := by
  change (Morita.toQuasiFunctor (DG.toFun a)).mapCohomology x = _
  exact Morita.toQuasiFunctor_cohomology (DG.toFun a) i j x

lemma DG.MarkedDG.res_marked (F : Morita.QuasiFunctor A B f) (s : Morita.DGFunctor C A) :
    (F.res s).markedMap = strict s ≫ F.markedMap := by
  change _ = ((Morita.toQuasiFunctor s).compose F).markedMap
  exact marked_eq.mpr ⟨.mk (F.bimodule.asRestriction s)
    (fun i => F.bimodule.asRestriction_h s (i := i) (F.mark (s.obj i)))⟩

lemma DG.MarkedDG.strict_id (X : DG.DGCat) : strict (𝟙 X) = 𝟙 _ := rfl

lemma DG.MarkedDG.strict_comp {X Y Z : DG.DGCat} (a : X ⟶ Y) (b : Y ⟶ Z) :
    strict (a ≫ b) = strict a ≫ strict b :=
  res_marked (Morita.toQuasiFunctor (DG.toFun b)) (DG.toFun a)

/-- Pass to marked arrow classes. -/
def DG.MarkedDG.Q : DG.DGCat ⥤ DG.MarkedDG where
  obj X := X.marked
  map := strict
  map_id := strict_id
  map_comp := strict_comp

end

end OAI.CategoryTheory
