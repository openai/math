import OAI.CategoryTheory.DG.DGCat.TrivialFibration
import OAI.CategoryTheory.DG.KernelEquivalence
import OAI.CategoryTheory.DG.TotalKernel.Diagonal
import OAI.CategoryTheory.DGCat.Collage

/-!
The collage of a kernel is left adjoint to the diagonal kernel functor.
-/

namespace OAI.CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace BigradedDG.Morita
open _root_.CategoryTheory Category Functor
open OAI.Algebra.BigradedComplex BigradedDG DGCat

namespace Bimodule.Collage
open DG

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} (P : Morita.Bimodule A B)

abbrev category := P.collage.toCategory

def sourceInclusion : A.toCategory ⟶ category P := P.sourceInclusion

def targetInclusion : B.toCategory ⟶ category P := P.targetInclusion

lemma subsingleton (i j) : Subsingleton ((category P).homComplex (.inr i) (.inl j)) :=
  inferInstanceAs (Subsingleton (⊥ : Submodule ℂ ℂ))

variable {T : DG.DGCat} (p : A.toCategory ⟶ T) (q : B.toCategory ⟶ T)
    (h : ∀ i j, P.c i j ⟶ T.homComplex (q.obj j) (p.obj i))

def liftObj : J ⊕ I → T.Obj
  | .inl j => q.obj j
  | .inr i => p.obj i

def liftMap : (a b : J ⊕ I) →
    Hom ((category P).homComplex a b)
      (T.homComplex (liftObj p q a) (liftObj p q b))
  | .inl j, .inr i => h i j
  | .inr _, .inl _ => 0
  | .inl j, .inl j' => q.map j j'
  | .inr i, .inr i' => p.map i i'

def lift
    (l : ∀ {i i' j} a m,
      h i' j ((P.pairLeft i i' j).e a m) =
        (T.comp _ _ _).e (p.map i i' a) (h i j m))
    (r : ∀ {i j j'} m b,
      h i j' ((P.pairRight i j j').e m b) =
        (T.comp _ _ _).e (h i j m) (q.map j' j b)) :
    category P ⟶ T where
  obj := liftObj p q
  map := liftMap P p q h
  map_unit a := by
    cases a; exacts [q.map_unit _, p.map_unit _]
  map_comp {a b c} y x := by
    have hx (e : x = 0) :
        (liftMap P p q h _ _).map (((category P).comp a b c).e y x) =
          (T.comp _ _ _).e ((liftMap P p q h _ _).map y) ((liftMap P p q h _ _).map x) := by
      simp [e]
    have hy (e : y = 0) :
        (liftMap P p q h _ _).map (((category P).comp a b c).e y x) =
          (T.comp _ _ _).e ((liftMap P p q h _ _).map y) ((liftMap P p q h _ _).map x) := by
      simp [e]
    cases a <;> cases b <;> cases c
    · exact q.map_comp y x
    · exact r y x
    · exact hy ((subsingleton ..).elim ..)
    · exact l y x
    · exact hx ((subsingleton ..).elim ..)
    · exact hx ((subsingleton ..).elim ..)
    · exact hy ((subsingleton ..).elim ..)
    · exact p.map_comp y x

abbrev mixedMap (f : category P ⟶ T) (i j) :
    P.c i j ⟶ T.homComplex (f.obj (.inl j)) (f.obj (.inr i)) :=
  f.map (.inl j) (.inr i)

lemma ext {f g : category P ⟶ T}
    (e : Collage.sourceInclusion P ≫ f = Collage.sourceInclusion P ≫ g)
    (w : Collage.targetInclusion P ≫ f = Collage.targetInclusion P ≫ g)
    (l : ∀ i j, HEq (mixedMap P f i j) (mixedMap P g i j)) :
    f = g := by
  have eq (a) : g.obj a = f.obj a := by
    cases a with
    | inl j => exact congrArg (fun k => k.obj j) w.symm
    | inr i => exact congrArg (fun k => k.obj i) e.symm
  apply DGCat.read_ext
  intro x
  cases x using DGCat.HomFiber.ind with | _ a b =>
  refine ⟨_, _, DGCat.mapsHomFiber f _ _, eq a, eq b, ?_⟩
  cases a <;> cases b
  · rename_i j k
    change HEq ((Collage.targetInclusion P ≫ g).map j k) ((Collage.targetInclusion P ≫ f).map j k)
    rw [w]
  · exact (l _ _).symm
  · rename_i i j
    suffices ∀ {S R : Cochain} (u : (category P).homComplex (.inr i) (.inl j) ⟶ S)
        (v : (category P).homComplex (.inr i) (.inl j) ⟶ R), S = R → HEq u v from
      this _ _ (congrArg₂ T.homComplex (eq _) (eq _))
    rintro _ _ u v rfl
    refine heq_of_eq (CochainMap.eq_of_apply_eq fun x => ?_)
    rw [(subsingleton P i j).elim x 0, CochainMap.map_zero, CochainMap.map_zero]
  · rename_i i k
    change HEq ((Collage.sourceInclusion P ≫ g).map i k) ((Collage.sourceInclusion P ≫ f).map i k)
    rw [e]

end Bimodule.Collage
end BigradedDG.Morita

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace DG.TotalKernel
open _root_.CategoryTheory Category Functor
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann BigradedDG.Morita.Bimodule
open MonoidalCategory
attribute [local irreducible] Grassmann.map Grassmann.bi

abbrev leftCat (X : TotalKernel) := X.base.1

abbrev rightCat (X : TotalKernel) := opp.obj X.base.2

def unopMap {A B : DG.DGCat} (f : B ⟶ opp.obj A) : opp.obj B ⟶ A :=
  opp.map f ≫ oppSquare.inv.app A

def opMap {A B : DG.DGCat} (f : opp.obj B ⟶ A) : B ⟶ opp.obj A :=
  oppSquare.hom.app B ≫ opp.map f

variable {X : TotalKernel}

def asKernel (X : TotalKernel) : Kernel (leftCat X) (rightCat X) :=
  DGModule.restrict (𝟙 _ ⊗ₘ oppSquare.inv.app X.base.2) X.rep

def bimodule (X : TotalKernel) :
    Morita.Bimodule (Morita.IndexedCategory.ofCategory (leftCat X))
      (Morita.IndexedCategory.ofCategory (rightCat X)) :=
  (asKernel X).bimodule

variable {a a' : (leftCat X).Obj} {b b' : X.base.2.Obj}

private lemma peel_actPair (x : GrassmannHom _ a a') (y : GrassmannHom X.base.2 b b')
    (m : X.envelopeFiber a b) :
    act X.asKernel (tensorHom x (op (op y))) m = X.actPair x y m := by
  have e : via (oppSquare.inv.app _) (op (op y)) = y :=
    Grassmann.map_id y
  unfold asKernel
  erw [act_restrict, via_tensorHom, via_id, e]
  rfl

private lemma transform_actPair (x : GrassmannHom _ a a') (y : GrassmannHom X.base.2 b b')
    (m : X.envelopeFiber a b) :
    Grassmann.leftAct X.bimodule x (Grassmann.rightAct X.bimodule m (op y)) = X.actPair x y m := by
  unfold bimodule
  erw [Kernel.leftAct_bimodule X.asKernel, Kernel.rightAct_bimodule X.asKernel, ← act_tensorHom]
  exact peel_actPair x y m

abbrev collage (X : TotalKernel) := Morita.Bimodule.Collage.category X.bimodule

abbrev includeLeft (X : TotalKernel) := Collage.sourceInclusion X.bimodule

abbrev includeRight (X : TotalKernel) := Collage.targetInclusion X.bimodule

variable {T : DG.DGCat}

noncomputable def collageUnit (X : TotalKernel) : X ⟶ diag.obj X.collage :=
  build (Y := diag.obj X.collage) X.includeLeft (opMap (B := X.base.2)
      (A := X.collage) X.includeRight) (fun a b => 𝟙 (X.value a b)) (by
    intro i i' j j' x y m
    have em : via X.includeLeft x = x := Grassmann.map_id x
    have wm : via X.includeRight (op y) = op y := Grassmann.map_id y
    erw [Grassmann.map_id, Grassmann.map_id]
    refine Eq.trans ?_ (actPair_diag (via X.includeLeft x)
        (via (opMap (B := X.base.2) (A := X.collage) X.includeRight) y) m).symm
    change X.actPair x y m = via X.includeLeft x ⋄ₛ Grassmann.mul (b := X.includeRight.obj j) m
      (via X.includeRight (op y))
    erw [em, wm]
    exact (transform_actPair x y m).symm)

variable (g : X ⟶ diag.obj T)

private lemma fiberHom_leftAct (x : GrassmannHom _ a a') (m : X.envelopeFiber a b) :
    mapEnvelope g (Grassmann.leftAct X.bimodule x m) = via g.base.1 x ⋄ₛ mapEnvelope g m := by
  have t := transform_actPair x (ident _ b) m
  erw [op_ident, rightAct_ident] at t
  erw [t, mapEnvelope_actPair, actPair_diag, via_ident, unop_ident, mul_ident]

private lemma fiberHom_rightAct (y : GrassmannHom X.base.2 b b') (m : X.envelopeFiber a b) :
    mapEnvelope g (Grassmann.rightAct X.bimodule m (op y)) = mapEnvelope g m ⋄ₛ unop
      (via g.base.2 y) := by
  have t := transform_actPair (ident _ a) y m
  erw [leftAct_ident] at t
  erw [t, mapEnvelope_actPair, actPair_diag, via_ident, ident_mul]

private def collageDesc : X.collage ⟶ T :=
  Collage.lift X.bimodule g.base.1 (unopMap g.base.2) (fiberHom g)
    (fun {_ _ _} => (pair_naturality_iff _ _ _ _ _).mp (fun x m => fiberHom_leftAct g x m))
    (fun {_ _ _} => (pair_naturality_iff _ _ _ _ _).mp (fun m y => fiberHom_rightAct g y m))

lemma fiberHom_collageHomEquiv (k : X.collage ⟶ T) (i j) :
    fiberHom (X.collageUnit ≫ diag.map k) i j =
      Collage.mixedMap X.bimodule k i j := by
  rw [fiberHom_comp]
  rfl

private lemma collageHomEquiv_collageDesc : X.collageUnit ≫ diag.map (collageDesc g) = g :=
  ext_fiberHom rfl (fun _ _ => heq_of_eq (fiberHom_collageHomEquiv ..))

lemma collageHomEquiv_inj :
    Function.Injective (fun k : X.collage ⟶ T => X.collageUnit ≫ diag.map k) := by
  intro k l e
  dsimp only at e
  apply Collage.ext
  · change (X.collageUnit ≫ diag.map k).base.1 = (X.collageUnit ≫ diag.map l).base.1
    rw [e]
  · change unopMap (X.collageUnit ≫ diag.map k).base.2 = unopMap (X.collageUnit ≫ diag.map l).base.2
    rw [e]
  · intro i j
    exact (heq_of_eq (fiberHom_collageHomEquiv k i j).symm).trans <| HEq.trans (by rw [e])
      (heq_of_eq (fiberHom_collageHomEquiv l i j))

private def collageHomEquiv : (X.collage ⟶ T) ≃ (X ⟶ diag.obj T) where
  toFun k := X.collageUnit ≫ diag.map k
  invFun := collageDesc
  left_inv _ := collageHomEquiv_inj (collageHomEquiv_collageDesc _)
  right_inv g := collageHomEquiv_collageDesc g

private lemma collageHomEquiv_natural (Y : TotalKernel) (U V : DG.DGCat) (k : U ⟶ V)
    (l : Y.collage ⟶ U) :
    collageHomEquiv (l ≫ k) = collageHomEquiv l ≫ diag.map k := by
  change Y.collageUnit ≫ diag.map _ = (Y.collageUnit ≫ diag.map l) ≫ _
  rw [diag.map_comp, Category.assoc]

noncomputable def collageFunctor : TotalKernel ⥤ DGCat :=
  Adjunction.leftAdjointOfEquiv (@collageHomEquiv) collageHomEquiv_natural

noncomputable def collageAdjunction : collageFunctor ⊣ diag :=
  Adjunction.adjunctionOfEquivLeft _ _

instance : collageFunctor.IsLeftAdjoint := collageAdjunction.isLeftAdjoint

lemma collageAdjunction_unit (X : TotalKernel) : collageAdjunction.unit.app X = X.collageUnit := by
  change X.collageUnit ≫ diag.map (𝟙 _) = _
  rw [diag.map_id, comp_id]

lemma collageUnit_natural {Y : TotalKernel} (f : X ⟶ Y) :
    X.collageUnit ≫ diag.map (collageFunctor.map f) = f ≫ Y.collageUnit := by
  rw [← collageAdjunction_unit, ← collageAdjunction_unit]
  exact (collageAdjunction.unit.naturality f).symm

lemma collageFunctor_map {Y : TotalKernel} (f : X ⟶ Y) (i j) :
    Collage.mixedMap X.bimodule (collageFunctor.map f) i j = fiberHom f i j := by
  refine (fiberHom_collageHomEquiv (collageFunctor.map f) i j).symm.trans ?_
  have e : HEq (fiberHom (X.collageUnit ≫ diag.map (collageFunctor.map f)) i j) (fiberHom (f ≫ Y.collageUnit) i j) := by rw [collageUnit_natural]
  exact (eq_of_heq e).trans ((fiberHom_comp ..).trans (comp_id (fiberHom f i j)))

end DG.TotalKernel
end

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace DG.TotalKernel
open _root_.CategoryTheory Category Functor
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open _root_.OAI.CategoryTheory.DG.DGCat BigradedDG.Morita.Bimodule
open MonoidalCategory

variable {X Y : TotalKernel} (f : X ⟶ Y)

lemma test_collageFunctor (W : MorphismProperty Cochain)
    (z : ∀ {S T : Cochain} (k : S ⟶ T), Subsingleton S → Subsingleton T → W k) :
    (∀ x y, W ((collageFunctor.map f).map x y)) ↔
      (∀ a b, W (f.base.1.map a b)) ∧ (∀ i j, W (f.base.2.map i j)) ∧
      ∀ a i, W (fiberHom f a i) := by
  constructor
  · intro h
    exact ⟨fun a b => h (.inr a) (.inr b), fun i j => h (.inl j) (.inl i),
      fun a i => by rw [← collageFunctor_map]; exact h (.inl i) (.inr a)⟩
  · rintro ⟨e,w,l⟩ (i|a) (j|b)
    · exact w j i
    · have h := l b i
      rw [← collageFunctor_map] at h
      exact h
    · exact z _ (Collage.subsingleton ..) (Collage.subsingleton ..)
    · exact e a b

private lemma iso_vacuous {S T : Cochain} (k : S ⟶ T)
    (s : Subsingleton S) (t : Subsingleton T) : IsIso k :=
  (Chains.iso_iff k).mpr ⟨fun _ _ _ => s.elim .., fun _ => ⟨0, t.elim ..⟩⟩

lemma surj_collageFunctor :
    Function.Surjective (collageFunctor.map f).obj ↔
      Function.Surjective f.base.1.obj ∧ Function.Surjective f.base.2.obj := by
  constructor
  · intro h
    constructor
    · intro a
      obtain ⟨i|x,e⟩ := h (.inr a)
      · cases e
      · exact ⟨x, Sum.inr.inj e⟩
    · intro b
      obtain ⟨i|x,e⟩ := h (.inl b)
      · exact ⟨i, Sum.inl.inj e⟩
      · cases e
  · rintro ⟨h,k⟩ (a|b)
    · obtain ⟨a, rfl⟩ := k a; exact ⟨.inl a, rfl⟩
    · obtain ⟨b, rfl⟩ := h b; exact ⟨.inr b, rfl⟩

lemma trivialFib_collageFunctor : trivialFib DG.DGCat (collageFunctor.map f) ↔
    trivialFib DG.DGCat f.base.1 ∧ trivialFib DG.DGCat f.base.2 ∧ ∀ a i,
      trivialFib Cochain (fiberHom f a i) := by
  rw [DGCat.trivialFib_iff, DGCat.trivialFib_iff, DGCat.trivialFib_iff, surj_collageFunctor,
      test_collageFunctor]
  · tauto
  · intro S T k s t
    have := iso_vacuous k s t
    exact (Chains.trivialFib_iff _).mpr ⟨inferInstance, WeakEq.iso _⟩

private def intervalToUnitCollage : interval (𝟙_ Cochain) ⟶ collageFunctor.obj (𝟙_ TotalKernel) :=
  Interval.lift (a := Sum.inl ()) (b := Sum.inr ()) (𝟙 (𝟙_ Cochain))

private instance : IsIso intervalToUnitCollage := by
  refine iso_of intervalToUnitCollage ⟨?_, ?_⟩ ?_
  · rintro (_|_) (_|_) h <;> cases h <;> rfl
  · rintro (_|_)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro (_|_) (_|_) _ _ rfl rfl
    · rw [Chains.iso_iff]
      change Function.Bijective (fun x : ℂ => x * 1)
      simp only [mul_one]
      exact Function.bijective_id
    · exact IsIso.id _
    · exact iso_vacuous _ (inferInstanceAs (Subsingleton Unit)) (Collage.subsingleton ..)
    · rw [Chains.iso_iff]
      change Function.Bijective (fun x : ℂ => x * 1)
      simp only [mul_one]
      exact Function.bijective_id

end DG.TotalKernel
end

end OAI.CategoryTheory
