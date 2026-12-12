import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import OAI.CategoryTheory.DG.Chains.Cofibrations
import OAI.CategoryTheory.DG.DGCat.QuasiEquivalence
import OAI.CategoryTheory.DG.DGGrothendieck
import OAI.LinearAlgebra.DirectSumPresentation

/-!
The orbit formula describes cohomological morphism spaces in a groupoid homotopy colimit by direct
sums.
-/

/-! ## Quotients and sums of complexes -/

namespace OAI.CategoryTheory.DG.DGCat

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

set_option backward.isDefEq.respectTransparency false

namespace Subcomplexes

open BigradedDG.Subquotient MonoidalCategory

variable {X Y Z : Cochain}

abbrev fromQuot (P : Subcomplex X) (f : X ⟶ Y) (h : ∀ x ∈ P.σ, f x = 0) :
    P.Q ⟶ Y where
  map := P.σ.liftQ f.map h
  preservesDegree := by
    intro i x hx
    obtain ⟨y, hy, rfl⟩ := X.cx.exists_homogeneous_lift P.graded hx
    exact f.preservesDegree hy
  comm := by
    intro x
    obtain ⟨x, rfl⟩ := P.range x
    exact f.comm x

section
variable (P : Subcomplex X) (Q : Subcomplex Y) (p : Pairing X Y Z)
  (h : ∀ x y, x ∈ P.σ → p.e x y = 0)
  (k : ∀ x y, y ∈ Q.σ → p.e x y = 0)

def pairQuot : Pairing P.Q Q.Q Z :=
  Q.descendR (P.descend p (fun x y => h _ y x.property)) (by
    intro y x
    obtain ⟨x, rfl⟩ := P.range x
    exact (P.descend_projection ..).trans (k _ _ y.property))

lemma pairQuot_emit (x y) :
    (pairQuot P Q p h k).e (P.projection x) (Q.projection y) = p.e x y := by
  rw [pairQuot, Q.descendR_projection, P.descend_projection]

end

lemma colimit_induction {J : Type} [SmallCategory J] {F : J ⥤ Cochain}
    {c : Cocone F} (hc : IsColimit c) {motive : c.pt → Prop}
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x+y))
    (mem : ∀ j x, motive (c.ι.app j x)) (x) : motive x := by
  let R (j : J) : Submodule ℂ c.pt := LinearMap.range (c.ι.app j).map
  let S := ⨆ j, R j
  let q : Chains.vectors.obj c.pt ⟶ ModuleCat.of ℂ (c.pt.V ⧸ S) := ModuleCat.ofHom S.mkQ
  have e : q = 0 := by
    refine (isColimitOfPreserves Chains.vectors hc).hom_ext fun j => ?_
    ext y
    exact (Submodule.Quotient.mk_eq_zero S).mpr
      (le_iSup R j ⟨y, rfl⟩)
  have hx : x ∈ S := (Submodule.Quotient.mk_eq_zero S).mp
    (ConcreteCategory.congr_hom e x)
  exact Submodule.iSup_induction (motive := motive) _ hx
    (by rintro j _ ⟨y, rfl⟩; exact mem j y) zero add

variable {I J : Type} (F : I → Cochain) (G : J → Cochain)

lemma sigma_induction {motive : (∐ F).V → Prop}
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x+y))
    (mem : ∀ i x, motive (Sigma.ι F i x)) (x) : motive x :=
  colimit_induction (colimit.isColimit (Discrete.functor F))
    (motive := motive) zero add (fun j => mem j.as) x

def sigmaCofan : IsColimit (Cofan.mk (∐ F) (Sigma.ι F)) :=
  Cofan.IsColimit.mk _ (fun s => Sigma.desc s.inj)
    (fun s j => Sigma.ι_comp_desc s.inj j)
    (fun s _ h => Sigma.hom_ext _ _ fun j => (h j).trans (Sigma.ι_comp_desc s.inj j).symm)

def leftTensor :=
  isColimitCofanMkObjOfIsColimit (tensorRight Y) F _ (sigmaCofan F)

def pairSigmaLeft (p : ∀ i, Pairing (F i) Y Z) : Pairing (∐ F) Y Z :=
  (product _ _).post (Cofan.IsColimit.desc (leftTensor F (Y := Y))
    (fun i => Tensor.lift (p i)))

lemma pairSigmaLeft_ι (p : ∀ i, Pairing (F i) Y Z) (i x y) :
    (pairSigmaLeft F p).e (Sigma.ι F i x) y = (p i).e x y :=
  DFunLike.congr_fun (Cofan.IsColimit.fac (leftTensor F (Y := Y))
    (A := Z) (fun j => Tensor.lift (p j)) i) ((product _ _).e x y)

def rightTensor :=
  isColimitCofanMkObjOfIsColimit (tensorLeft X) G _ (sigmaCofan G)

def pairSigmaRight (p : ∀ j, Pairing X (G j) Z) : Pairing X (∐ G) Z :=
  (product _ _).post (Cofan.IsColimit.desc (rightTensor G (X := X))
    (fun j => Tensor.lift (p j)))

lemma pairSigmaRight_ι (p : ∀ j, Pairing X (G j) Z) (j x y) :
    (pairSigmaRight G p).e x (Sigma.ι G j y) = (p j).e x y :=
  DFunLike.congr_fun (Cofan.IsColimit.fac (rightTensor G (X := X))
    (A := Z) (fun i => Tensor.lift (p i)) j) ((product _ _).e x y)

def pairSigma (p : ∀ i j, Pairing (F i) (G j) Z) : Pairing (∐ F) (∐ G) Z :=
  pairSigmaLeft F fun i => pairSigmaRight G (p i)

lemma pairSigma_ι (p : ∀ i j, Pairing (F i) (G j) Z) (i j x y) :
    (pairSigma F G p).e (Sigma.ι F i x) (Sigma.ι G j y) = (p i j).e x y := by
  rw [pairSigma, pairSigmaLeft_ι, pairSigmaRight_ι]

end Subcomplexes

end

end OAI.CategoryTheory.DG.DGCat

namespace OAI.CategoryTheory.DG.DGCat

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

set_option backward.isDefEq.respectTransparency false

namespace Subcomplexes

variable {X Y Z T : Cochain}

lemma shortExact (S : ShortComplex Cochain)
    (i : Function.Injective S.f) (s : Function.Surjective S.g)
    (k : ∀ x, S.g x = 0 → ∃ y, S.f y = x) : S.ShortExact where
  mono_f := (Chains.mono_iff _).mpr i
  epi_g := (Chains.epi_iff _).mpr s
  exact := by
    refine (S.exact_map_iff_of_faithful Chains.vectors).mp ?_
    refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr ?_
    intro x
    refine ⟨k x, ?_⟩
    rintro ⟨y, rfl⟩
    exact DFunLike.congr_fun S.zero y

lemma weakEq_section {f : X ⟶ Y} {g : Z ⟶ T} (h : WeakEq g)
    (i : X ⟶ Z) (r : Z ⟶ X) (j : Y ⟶ T) (s : T ⟶ Y)
    (ir : i ≫ r = 𝟙 X) (js : j ≫ s = 𝟙 Y)
    (sq : i ≫ g = f ≫ j) (sq' : r ≫ f = g ≫ s) : WeakEq f := by
  let a : RetractArrow f g := ⟨
    CategoryTheory.Arrow.homMk i j sq, CategoryTheory.Arrow.homMk r s sq',
    CategoryTheory.Arrow.hom_ext _ _ ir js⟩
  have : IsIso (ho f) := MorphismProperty.of_retract
    (P := MorphismProperty.isomorphisms _) (a.map (localizationFunctor Cochain)) h.isIso
  exact weakEq_of_ho_isIso f

open MorphismProperty

lemma weakEq_sigma {I : Type} {F G : I → Cochain} (g : (∐ F) ⟶ ∐ G)
    (f : ∀ i, F i ⟶ G i)
    (sq : ∀ i, Sigma.ι F i ≫ g = f i ≫ Sigma.ι G i) :
    WeakEq g ↔ ∀ i, WeakEq (f i) := by
  classical
  constructor
  · intro h i
    refine weakEq_section h (Sigma.ι F i) (Sigma.π F i) (Sigma.ι G i) (Sigma.π G i)
      ?_ ?_ (sq i) ?_
    · rw [Sigma.ι_π, dite_eq_left rfl]; rfl
    · rw [Sigma.ι_π, dite_eq_left rfl]; rfl
    refine Sigma.hom_ext _ _ fun k => ?_
    rw [← Category.assoc, Sigma.ι_π, ← Category.assoc, sq, Category.assoc, Sigma.ι_π]
    by_cases e : k = i
    · cases e; simp
    · simp [e]
  · intro h
    exact IsStableUnderColimitsOfShape.condition (W := equivs Cochain)
      _ _ _ _ (sigmaCofan F) (sigmaCofan G)
      (Discrete.natTrans (fun i => f i.as)) (fun i => h i.as) g
      (fun i => sq i.as)

def colimitUnion {J : Type} [SmallCategory J] [IsFiltered J] {F : J ⥤ Cochain}
    (c : Cocone F) (i : ∀ j, Function.Injective (c.ι.app j))
    (s : ∀ x : c.pt, ∃ j y, c.ι.app j y = x) : IsColimit c :=
  isColimitOfReflects Chains.vectors
    (isColimitOfReflects (forget _)
      (Types.FilteredColimit.isColimitOf' _ _ (fun x => by
        obtain ⟨j, y, e⟩ := s x
        exact ⟨j, y, e.symm⟩) (fun j _ _ h =>
          ⟨j, 𝟙 j, congrArg _ (i j h)⟩)))

end Subcomplexes

end

end OAI.CategoryTheory.DG.DGCat

/-! ## Descent input for groupoid computations -/

namespace OAI.CategoryTheory.DG.GroupoidColimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits
open OAI.Algebra.BigradedComplex BigradedDG

attribute [local instance] DGCat.relativeDK

class GrothendieckColimit : Prop where
  desc {I : Type} [Groupoid.{0} I] {X : I ⥤ DG.DGCat} (c : Cocone X) :
    IsHocolim (ho c.ι) → DGCat.DKEquivalence (DGGrothendieck.desc c)

end

end OAI.CategoryTheory.DG.GroupoidColimit

/-! Direct sums in cohomology. -/

namespace OAI.CategoryTheory.DG.GroupoidColimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits
open OAI.Algebra.BigradedComplex BigradedDG

abbrev mapHLinear {X Y : Cochain} (f : X ⟶ Y) :
    X.coh →ₗ[ℂ] Y.coh := (mapH f).map

lemma mapHLinear_comp {X Y Z : Cochain} (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    mapHLinear (f ≫ g) x = mapHLinear g (mapHLinear f x) := by
  obtain ⟨x, h, rfl⟩ := X.surj x
  rfl

lemma mapHLinear_id (X : Cochain) (x) : mapHLinear (𝟙 X) x = x := by
  obtain ⟨x, h, rfl⟩ := X.surj x
  rfl

lemma mapHLinear_zero {X Y : Cochain} (x) : mapHLinear (0 : X ⟶ Y) x = 0 := by
  obtain ⟨x, h, rfl⟩ := X.surj x
  exact Y.cl_zero _

lemma mapHLinear_bijective {X Y : Cochain} (f : X ⟶ Y) [IsIso f] :
    Function.Bijective (mapHLinear f) :=
  Function.bijective_iff_has_inverse.mpr ⟨mapHLinear (inv f),
    fun _ => by rw [← mapHLinear_comp, IsIso.hom_inv_id, mapHLinear_id],
    fun _ => by rw [← mapHLinear_comp, IsIso.inv_hom_id, mapHLinear_id]⟩

variable {I : Type} (A : I → Cochain)

private lemma finite_decomposition [DecidableEq I] (x : (∐ A).V) :
    ∃ s : Finset I, ∀ t : Finset I, s ⊆ t →
      ∑ i ∈ t, (Sigma.ι A i).map ((Sigma.π A i).map x) = x := by
  revert x
  refine DGCat.Subcomplexes.sigma_induction A ?_ ?_ ?_
  · exact ⟨∅, by simp⟩
  · rintro x y ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u ∪ v, ?_⟩
    intro t h
    obtain ⟨h₁, h₂⟩ := Finset.union_subset_iff.mp h
    simp only [map_add, Finset.sum_add_distrib, hu t h₁, hv t h₂]
  intro i x
  refine ⟨{i}, ?_⟩
  intro t h
  change ∑ j ∈ t, (Sigma.ι A j).map ((Sigma.ι A i ≫ Sigma.π A j).map x) = _
  rw [Finset.sum_eq_single_of_mem i (h (Finset.mem_singleton_self _))]
  · rw [Sigma.ι_π_eq_id]
    rfl
  intro j _ ne
  rw [Sigma.ι_π_of_ne A ne.symm]
  exact map_zero _

lemma directSum_sigma :
    LinearAlgebra.DirectSumPresentation (fun i => mapHLinear (Sigma.ι A i)) := by
  classical
  constructor
  · intro x
    obtain ⟨x, hx, rfl⟩ := (∐ A).surj x
    obtain ⟨s, h⟩ := finite_decomposition A x
    refine ⟨s, fun i => mapHLinear (Sigma.π A i) ((∐ A).cl x hx), ?_⟩
    change ∑ i ∈ s, (∐ A).onto
      ⟨(Sigma.ι A i).map ((Sigma.π A i).map x),
        map_closed _ (map_closed _ hx)⟩ = (∐ A).onto ⟨x, hx⟩
    rw [← map_sum]
    congr 1
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact h s le_rfl
  intro s x e i hi
  apply_fun (mapHLinear (Sigma.π A i)) at e
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi] at e
  · rwa [← mapHLinear_comp, Sigma.ι_π_eq_id, mapHLinear_id] at e
  intro j _ ne
  rw [← mapHLinear_comp, Sigma.ι_π_of_ne A ne, mapHLinear_zero]

end

end OAI.CategoryTheory.DG.GroupoidColimit

/-! ## The orbit Hom formula -/

namespace OAI.CategoryTheory.DG.GroupoidColimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits
open OAI.Algebra.BigradedComplex BigradedDG

open _root_.OAI.CategoryTheory.DG.DGCat Descent

attribute [local instance] DGCat.relativeDK

variable {I : Type} [Groupoid.{0} I] {X : I ⥤ DG.DGCat}
variable {B : DG.DGCat} {u : X ⟶ (Functor.const I).obj B} {i j : I}

/-- Action preserves strict image object. -/
lemma fixed (u : X ⟶ (Functor.const I).obj B)
    (g : i ⟶ j) (x : (X.obj i).Obj) :
    (u.app j).obj ((X.map g).obj x) = (u.app i).obj x :=
  DGCat.obj_congr ((Cocone.mk B u).w g) x

private lemma cast_mapHom {A : DG.DGCat} (f : A ⟶ B) {x y a}
    (h : f.obj x = a) (m : A.homComplex x y) :
    eqUnit h.symm ≫ₑ f.map x y m =
      (DGCat.on f h rfl).map m := by
  cases h
  exact unit_compose _

variable (x : (X.obj i).Obj) (y : (X.obj j).Obj)

private lemma leftFac (g : i ⟶ j) :
    Sigma.ι (DGGrothendieck.homSummand X ⟨i, x⟩ ⟨j, y⟩) g ≫
      (DGGrothendieck.desc (Cocone.mk B u)).map ⟨i, x⟩ ⟨j, y⟩ =
        DGCat.on (u.app j) (fixed u g x) rfl := by
  apply CochainMap.eq_of_apply_eq
  intro m
  exact ((DGGrothendieck.strict (Cocone.mk B u)).action_incl (refl (X.map g) x) m).trans
    (cast_mapHom (u.app j) (fixed u g x) m)

variable [GrothendieckColimit]

lemma left (hu : IsHocolim (ho u)) :
    LinearAlgebra.DirectSumPresentation (fun g : i ⟶ j =>
      mapHLinear (DGCat.on (u.app j) (fixed u g x) (b := y) rfl)) := by
  refine (directSum_sigma (DGGrothendieck.homSummand X ⟨i, x⟩ ⟨j, y⟩)).post
    (mapHLinear ((DGGrothendieck.desc (Cocone.mk B u)).map ⟨i, x⟩ ⟨j, y⟩)) ?_ ?_
  · exact (quasi_iff_total _).mp ((GrothendieckColimit.desc ⟨B, u⟩ hu).1 _ _)
  intro g m
  rw [← mapHLinear_comp, leftFac]

omit [GrothendieckColimit] in
private lemma back (g : j ⟶ i) :
    (X.map (CategoryTheory.inv g)).obj ((X.map g).obj y) = y :=
  DGCat.obj_congr (show X.map g ≫ X.map (CategoryTheory.inv g) = 𝟙 _ by
    rw [← X.map_comp, IsIso.hom_inv_id, X.map_id]) y

lemma directSum (hu : IsHocolim (ho u)) :
    LinearAlgebra.DirectSumPresentation (fun g : j ⟶ i =>
      mapHLinear (DGCat.on (u.app i) (a := x) rfl (fixed u g y))) := by
  refine (left x y hu).exchange
    (g := fun g : j ⟶ i => mapHLinear (DGCat.on (u.app i) (a := x) rfl (fixed u g y)))
    (fun g => CategoryTheory.inv g) ?_
    (fun g m => mapHLinear (DGCat.on (X.map (CategoryTheory.inv g)) (a := x) rfl (back y g)) m)
    (fun g => mapHLinear_bijective (DGCat.on (X.map (CategoryTheory.inv g)) (a := x) rfl (back y g))) ?_
  · exact Function.bijective_iff_has_inverse.mpr
      ⟨fun g => CategoryTheory.inv g, fun _ => by simp, fun _ => by simp⟩
  intro g m
  rw [← mapHLinear_comp, DGCat.on_comp,
    DGCat.on_congr ((Cocone.mk B u).w (CategoryTheory.inv g)) _ _ rfl (fixed u g y)]

end

end OAI.CategoryTheory.DG.GroupoidColimit

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits
open OAI.Algebra.BigradedComplex BigradedDG
open _root_.OAI.CategoryTheory.DG.DGCat

attribute [local instance] DGCat.relativeDK

set_option backward.isDefEq.respectTransparency false

variable {A B C : DG.DGCat}

namespace DGCat

namespace InDerivedImage

open EquivalenceTest

abbrev L := Discrete Unit

def isoClasses : Ho DG.DGCat ⥤ Type :=
  Ho.ext (test L true) (fun _ _ _ hf => (dk_iff _).mp hf true L)

theorem isoClasses_ho (f : A ⟶ B) :
    isoClasses.map (ho f) = (test L true).map f :=
  Ho.ext_map_ho ..

def toIsoClass (a : A.Obj) : FunctorIsoClasses L (HCategory true A) :=
  ⟦(const L).obj ⟨a⟩⟧

theorem toIsoClass_ho (f : A ⟶ B) (a : A.Obj) :
    isoClasses.map (ho f) (toIsoClass a) = toIsoClass (f.obj a) := by
  rw [isoClasses_ho]
  exact Quotient.sound ⟨constComp ..⟩

end InDerivedImage

open InDerivedImage

/-- In the essential image of a derived arrow. -/
def InDerivedImage (f : DerivedHom A B) (b : B.Obj) : Prop :=
  ∃ a, isoClasses.map f a = toIsoClass b

theorem InDerivedImage.of_comp {f : DerivedHom A B} {g : DerivedHom B C} {c : C.Obj}
    (h : InDerivedImage (f ≫ g) c) : InDerivedImage g c := by
  obtain ⟨a, ha⟩ := h
  rw [isoClasses.map_comp] at ha
  exact ⟨isoClasses.map f a, ha⟩

theorem InDerivedImage.postcomp {f : DerivedHom A B} {b : B.Obj}
    (h : InDerivedImage f b) (g : B ⟶ C) : InDerivedImage (f ≫ ho g) (g.obj b) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  rw [isoClasses.map_comp, ← toIsoClass_ho, ←ha]
  rfl

theorem InDerivedImage.image {f : A ⟶ B} {b : B.Obj}
    (h : InDerivedImage (ho f) b) : ∃ a, B.bundled.Isomorphic (f.obj a) b := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  rw [isoClasses_ho] at hq
  have e : IsIsomorphic (x ⋙ HCategory.map true f) ((const L).obj ⟨b⟩) :=
    Quotient.exact (s := isIsomorphicSetoid _) hq
  obtain ⟨i⟩ := e
  exact ⟨(x.obj ⟨()⟩).obj, ⟨HCategory.toIso (i.app ⟨()⟩)⟩⟩

theorem subsingleton_of_isomorphicH₀ {x x' y y' : A.Obj}
    (hx : A.bundled.Isomorphic x x') (hy : A.bundled.Isomorphic y y')
    (h : Subsingleton (A.bundled.cohomology x y)) :
    Subsingleton (A.bundled.cohomology x' y') := by
  obtain ⟨i⟩ := hx
  obtain ⟨j⟩ := hy
  let o (x : A.Obj) : HCategory false A := ⟨x⟩
  let e : (o x ⟶ o y) ≃ (o x' ⟶ o y') :=
    Iso.homCongr (HCategory.ofIso i) (HCategory.ofIso j)
  have : Subsingleton (o x ⟶ o y) := ⟨fun _ _ => Subtype.ext (h.elim ..)⟩
  have s := e.symm.injective.subsingleton
  exact ⟨fun a b => congrArg Subtype.val
    (s.elim ⟨a, by simp⟩ ⟨b, by simp⟩)⟩

theorem subsingleton_ofDK {u : A ⟶ B} (hu : DKEquivalence u) {x y : A.Obj}
    (h : Subsingleton (B.bundled.cohomology (u.obj x) (u.obj y))) :
    Subsingleton (A.bundled.cohomology x y) :=
  ⟨fun _ _ => ((quasi_iff_total _).mp (hu.1 x y)).1 (h.elim _ _)⟩

end DGCat

namespace IsSumHocolim

open GroupoidColimit

section
variable {I J : Type} [Groupoid.{0} I] [Groupoid.{0} J]

private local instance : Groupoid.{0} (I ⊕ J) :=
  haveI : IsGroupoid (I ⊕ J) := ⟨fun f => by cases f <;> infer_instance⟩
  Groupoid.ofIsGroupoid

variable {X : I ⥤ DG.DGCat} {Y : J ⥤ DG.DGCat}
  {p : X ⟶ (const I).obj A} {q : Y ⟶ (const J).obj A}
  [GrothendieckColimit]

theorem both_directSum (h : IsSumHocolim (ho p) (ho q))
    {i j : I} (x : (X.obj i).Obj) (y : (X.obj j).Obj) :
    LinearAlgebra.DirectSumPresentation (fun g : j ⟶ i =>
      mapHLinear (DGCat.on (p.app i) (a := x) rfl (fixed p g y))) := by
  have m := GroupoidColimit.directSum (i := .inl i) (j := .inl j) x y h.glue_isCocone
  exact m.exchange ULift.up (Equiv.ulift.symm.bijective) (fun _ a => a)
    (fun _ => Function.bijective_id) (fun _ _ => rfl)

theorem both_crossHom_zero (h : IsSumHocolim (ho p) (ho q))
    {i : I} {j : J} {x y : A.Obj}
    (hx : InDerivedImage (hoEval i (ho p)) x)
    (hy : InDerivedImage (hoEval j (ho q)) y) :
    Subsingleton (A.bundled.cohomology x y) := by
  rw [hoEval_ho] at hx hy
  obtain ⟨x, ex⟩ := hx.image
  obtain ⟨y, ey⟩ := hy.image
  apply subsingleton_of_isomorphicH₀ ex ey
  have m := GroupoidColimit.directSum (i := .inl i) (j := .inr j) x y h.glue_isCocone
  exact m.subsingleton ⟨fun f => hom_inr_inl_false _ _ f⟩

end

private local instance : Groupoid.{0} (Discrete Unit) :=
  Groupoid.ofIsGroupoid

private abbrev unitObj : Discrete Unit := ⟨()⟩

private def isTerminalUnit : IsTerminal unitObj :=
  haveI (x : Discrete Unit) : Unique (x ⟶ unitObj) :=
    { default := eqToHom (by cases x; rfl)
      uniq := fun _ => Subsingleton.elim .. }
  IsTerminal.ofUnique unitObj

variable [ExtendsLeft DG.DGCat] [HasInitial DG.DGCat] [HasPushouts DG.DGCat]
variable [HasCofFactorization DG.DGCat] [CofCategory DG.DGCat]
variable [GrothendieckColimit]

/-- The orbit formula with complementary summand. -/
theorem directSum
    {I J : Type} [Groupoid.{0} I] [SmallCategory J]
    {X : I ⥤ DG.DGCat} {Y : J ⥤ DG.DGCat}
    {p : X ⟶ (const I).obj A} {q : DerivedHom Y ((const J).obj A)}
    (h : IsSumHocolim (ho p) q)
    {i j : I} (x : (X.obj i).Obj) (y : (X.obj j).Obj) :
    LinearAlgebra.DirectSumPresentation (fun g : j ⟶ i =>
      mapHLinear (DGCat.on (p.app i) (a := x) rfl (fixed p g y))) := by
  obtain ⟨_, _, _, u, _, w, -, -, t⟩ := h.symm.replaceSummand cofibrationAxioms isTerminalUnit
  rw [hoConst_ho, ← ho_comp] at t
  have m := t.symm.both_directSum x y
  let k := mapHLinear (DGCat.on u (a := (p.app i).obj x) (b := (p.app j).obj y) rfl rfl)
  let e := LinearEquiv.ofBijective k
    ((quasi_iff_total _).mp (((weakEq_dk _).mp w).1 _ _))
  refine m.post e.symm.toLinearMap e.symm.bijective ?_
  intro g z
  apply e.symm_apply_eq.mpr
  simpa only [DGCat.on_comp] using!
    (mapHLinear_comp (DGCat.on (p.app i) rfl (fixed p g y)) (DGCat.on u rfl rfl) z)

variable {I J : Type} [SmallCategory I] [SmallCategory J]
  {X : I ⥤ DG.DGCat} {Y : J ⥤ DG.DGCat}
  {p : DerivedHom X ((const I).obj A)} {q : DerivedHom Y ((const J).obj A)}
  {i : I} {j : J} {x y : A.Obj}

omit [GrothendieckColimit] in
private theorem replaceWithImage (h : IsSumHocolim p q)
    (hx : InDerivedImage (hoEval i p) x)
    (hy : InDerivedImage (hoEval j q) y) :
    ∃ (B : DG.DGCat) (u : A ⟶ B)
      (Z : Discrete Unit ⥤ DG.DGCat) (z : Z ⟶ (const _).obj B),
      DKEquivalence u ∧
      IsSumHocolim (ho z) (q ≫ hoConst J (ho u)) ∧
      InDerivedImage (hoEval unitObj (ho z)) (u.obj x) ∧
      InDerivedImage (hoEval j (q ≫ hoConst J (ho u))) (u.obj y) := by
  obtain ⟨D, f, B, u, g, w, -, a, t⟩ := h.replaceSummand cofibrationAxioms isTerminalUnit
  refine ⟨B, u, _, _, w, t, ?_, ?_⟩
  · have h := congrArg (hoEval i).map a
    erw [HoAction.comp, hoEval_hoConst, HoAction.comp, hoEval_hoConst] at h
    rw [← hoConst_ho, hoEval_hoConst]
    exact InDerivedImage.of_comp (f := hoEval i f) (by rw [h]; exact hx.postcomp u)
  · rw [HoAction.comp, hoEval_hoConst]
    exact hy.postcomp u

/-- H from an object of one summand to the other vanishes. -/
theorem crossHom_zero (h : IsSumHocolim p q)
    (hx : InDerivedImage (hoEval i p) x)
    (hy : InDerivedImage (hoEval j q) y) :
    Subsingleton (A.bundled.cohomology x y) := by
  obtain ⟨_, _, _, _, w, t, hx', hy'⟩ := h.replaceWithImage hx hy
  obtain ⟨_, _, _, _, d, r, hy'', hx''⟩ := t.symm.replaceWithImage hy' hx'
  rw [hoConst_ho, ← ho_comp] at r hx''
  exact subsingleton_ofDK w
    (subsingleton_ofDK d (r.symm.both_crossHom_zero hx'' hy''))

end IsSumHocolim

end

end OAI.CategoryTheory.DG
