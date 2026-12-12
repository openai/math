import OAI.AlgebraicTopology.SimplicialSet.Diagonal

/-!
The diagonal of the simplicial replacement gives the homotopy colimit of a diagram of simplicial
sets.
-/

namespace OAI.AlgebraicTopology.SimplicialSet.Coproduct

open _root_.CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  SimplicialObject Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section

open KanTest

universe u
variable {I : Type u} (A : I→SSet.{u})

def obj : SSet.{u} where
 obj n := Σ i : I, (A i).obj n
 map g := ↾fun x => ⟨x.1, (A x.1).map g x.2⟩
 map_id x:= by apply ConcreteCategory.ext_apply; rintro ⟨i,h⟩; exact congrArg (fun y:(A i).obj x=> (Sigma.mk (β:=fun i=>(A i).obj x) i y)) (ConcreteCategory.congr_hom ((A i).map_id x) h)
 map_comp σ τ:= by apply ConcreteCategory.ext_apply; rintro ⟨i,h⟩; change Sigma.mk i _=Sigma.mk i _; rw [(A i).map_comp]; rfl

include I

def inclusion (i : I) : A i ⟶ obj A where
 app n := ↾fun x => (⟨i, x⟩ : (obj A).obj n)
 naturality := by intros; rfl

variable {A} {T : SSet.{u}}

def desc (f : ∀ i, A i⟶ T) : obj A⟶ T where
 app n := ↾fun x => (f x.1).app n x.2
 naturality := by intros n m k; apply ConcreteCategory.ext_apply; rintro ⟨i,w⟩; exact ConcreteCategory.congr_hom ((f i).naturality k) w

def homotopyOfComponents {f g : obj A ⟶ T} (h : ∀ i, SSet.Homotopy (inclusion A i ≫ f)
      (inclusion A i ≫ g)) :
    SSet.Homotopy f g := by
 refine { h := { app := fun n => ↾fun x => ((h x.1.1).h).app n ((x.1.2, x.2) : (A x.1.1 ⊗Δ[1]).obj n)
                 naturality := ?_ }
          h₀ := ?_
          h₁ := ?_
          rel := ?_ }
 · intros n m k; apply ConcreteCategory.ext_apply; rintro ⟨⟨i, x⟩, y⟩; exact ConcreteCategory.congr_hom ((h i).h.naturality k) ⟨x, y⟩
 · apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; rintro ⟨i, x⟩; exact ConcreteCategory.congr_hom (congr_app (SSet.Homotopy.h₀ (h i)) n) x
 · apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; rintro ⟨i, x⟩; exact ConcreteCategory.congr_hom (congr_app (SSet.Homotopy.h₁ (h i)) n) x
 apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; rintro ⟨⟨x, g⟩, c⟩; exact False.elim (Set.notMem_empty x g)

lemma homotopyClasses_ext [KanComplex T] (u v : HomotopyClasses (obj A) T)
    (h : ∀ i, precompose (inclusion A i) u = precompose (inclusion A i) v) : u = v := by
 obtain ⟨u, rfl⟩ := Quot.exists_rep u; obtain ⟨v, rfl⟩ := Quot.exists_rep v
 exact Quot.sound ⟨homotopyOfComponents (A := A) (f := u) (g := v)
     (fun i => (KanHomotopy.nonempty_homotopy_of_eq (h i)).some)⟩

variable {B : I→SSet.{u}} (f : ∀ i, A i ⟶ B i)

def map := desc (fun i => f i≫ inclusion B i)

lemma inclusion_map (i) : inclusion A i ≫ map f = f i≫ inclusion B i := rfl

open Classical Function

lemma weakEquiv_map (q : ∀ i, IsWeakEquiv (f i)) : IsWeakEquiv (map f) := by
 intro Z hz; have := hz; constructor
 · intro x y t
   refine homotopyClasses_ext x y (fun i => (q i Z hz).1 ?_); rw [precompose_comp, precompose_comp, ← inclusion_map, ← precompose_comp, ←precompose_comp, t]
 intro x
 choose t h using (fun i => ((q i Z hz).2) (precompose (inclusion A i) x))
 choose m v using (fun i => Quot.exists_rep (t i))
 let y := desc m
 refine ⟨Quot.mk _ y, homotopyClasses_ext _ x (fun i => ?_)⟩
 rw [precompose_comp, inclusion_map, ← precompose_comp]
 change precompose (f i) (Quot.mk _ (m i)) = _
 rw [show Quot.mk _ _ = t i from v i]; exact h i

end

end OAI.AlgebraicTopology.SimplicialSet.Coproduct

namespace OAI.AlgebraicTopology.SimplicialSet.NerveSimplex

open _root_.CategoryTheory Simplicial SimplicialObject Opposite Limits HomotopicalAlgebra
open SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section

open Lifting

universe u v
variable {C D : Type u}[Category.{v} C][Category.{v} D] (F : C ⥤ D)

abbrev SimplexOp := SimplexCategoryᵒᵖ

abbrev Vertices (m : SimplexOp) := Fin (m.unop.len+1)

abbrev Simplex (C : Type u)[Category* C] (m : SimplexOp) := (nerve C).obj m

 variable {F}

variable (F)

variable {m n : SimplexOp}

open Coproduct KanTest

omit F in
lemma weakEquiv_of_iso {X Y : SSet.{u}} (e : X ≅ Y) : IsWeakEquiv e.hom := by
 intro Z _
 refine Function.bijective_iff_has_inverse.mpr ?_
 let u (x : HomotopyClasses X Z) : HomotopyClasses Y Z := precompose e.inv x
 use u; constructor
 all_goals intro x; induction x using Quot.inductionOn with
 | _ x=> apply congrArg (Quot.mk _); simp

end

end OAI.AlgebraicTopology.SimplicialSet.NerveSimplex

namespace OAI.AlgebraicTopology.SimplicialSet

open Function _root_.CategoryTheory Limits Opposite Simplicial SSet
open Lifting
open scoped Simplicial

noncomputable section

namespace HomotopyColimit
universe u v
variable {C D : Type u}[Category.{v} C][Category.{v} D] (F : C⥤D)

abbrev level (T : D⥤SSet.{max u v}) (m : SimplexCategoryᵒᵖ) :=
  T ⋙ (CategoryTheory.evaluation _ _).obj m

variable (X : D⥤SSet.{max u v})
variable (T : C⥤ Type max u v)

variable {F X T}

def levelMap {m n : SimplexCategoryᵒᵖ} (σ : m⟶n) : level X m ⟶ level X n where
 app i := (X.obj i).map σ
 naturality _l _r t := ((X.map t).naturality σ).symm

variable (F X)

abbrev simplicialReplacement : SimplicialObject SSet.{max u v} :=
 (({ obj := level X
     map := levelMap (X := X)
     map_id := by intro i; apply NatTrans.ext; funext x; exact (X.obj x).map_id _
     map_comp := by intros; apply NatTrans.ext; funext x; exact (X.obj x).map_comp .. } : SimplicialObject (D⥤ Type (max u v))) ⋙ Functor.elementsFunctor) ⋙ nerveFunctor

def elementsReindex (m) : (level (F ⋙ X) m).Elements ⥤ (level X m).Elements where
 obj z := (level X m).elementsMk (F.obj z.1) z.2
 map {_x _y} f := ⟨F.map f.hom, f.map_val⟩
 map_comp _ _ := CategoryTheory.Functor.Elements.Hom.ext (F.map_comp ..)
 map_id _ := CategoryTheory.Functor.Elements.Hom.ext (F.map_id ..)

abbrev replacementReindex : simplicialReplacement (F ⋙ X) ⟶ simplicialReplacement X where
 app n := nerveMap (elementsReindex F X n)
 naturality _ _ σ := by apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; intro z; rfl

variable (m : SimplexCategoryᵒᵖ) (x : (level X m).Elements)

open KanTest Lifting

def hocolim := diagonal (simplicialReplacement X)

def reindex : hocolim (F ⋙ X) ⟶ hocolim X := RelativeDiagonal.map (replacementReindex F X)

end HomotopyColimit

end

end OAI.AlgebraicTopology.SimplicialSet

namespace OAI.AlgebraicTopology.SimplicialSet

open Function _root_.CategoryTheory Limits Opposite Simplicial SSet
open Lifting
open scoped Simplicial

noncomputable section

namespace HomotopyColimit
open NerveSimplex (SimplexOp Simplex Vertices)
universe u v
variable {C : Type u}[Category.{v} C] {T U : C⥤ SSet.{max u v}} (L : T⟶U)

section
variable (D : SimplicialObject SSet.{u})

abbrev flip : SimplicialObject SSet.{u} := D.flip

def diagonalFlipIso : diagonal D ≅ diagonal (flip D) where
 hom := ⟨fun i => ↾fun x => x, fun i j f => by
    apply ConcreteCategory.ext_apply; intro x; exact ConcreteCategory.congr_hom ((D.map f).naturality f) x ⟩
 inv := ⟨fun i => ↾fun x => x, fun i j f => by
    apply ConcreteCategory.ext_apply; intro x; exact ConcreteCategory.congr_hom ((D.map f).naturality f).symm x⟩

end

section

abbrev flipMap {T U : SimplicialObject SSet.{u}} (f : T⟶ U) : flip T⟶flip U :=
  (CategoryTheory.flipFunctor _ _ _).map f

private lemma diagonalFlipIso_natural {T U : SimplicialObject SSet.{u}} (f : T⟶ U) :
    RelativeDiagonal.map f ≫ (diagonalFlipIso U).hom = (diagonalFlipIso T).hom ≫
      RelativeDiagonal.map (flipMap f) := by
  rfl

end

abbrev levelTransformation (m : SimplexCategoryᵒᵖ) : level T m ⟶ level U m where
 app x := (L.app x).app m
 naturality _u _v e := congr_app (L.naturality e) m

def replacementMap : simplicialReplacement T ⟶ simplicialReplacement U := by
 let g : (({ obj := level T
             map := levelMap (X := T)
             map_id := by intro i; apply NatTrans.ext; funext x; exact (T.obj x).map_id _
             map_comp := by intros; apply NatTrans.ext; funext x; exact (T.obj x).map_comp .. } : SimplicialObject (C⥤ Type (max u v)))) ⟶
      (({ obj := level U, map := levelMap (X := U)
          map_id := by intro i; apply NatTrans.ext; funext x; exact (U.obj x).map_id _
          map_comp := by intros; apply NatTrans.ext; funext x; exact (U.obj x).map_comp .. } : SimplicialObject (C⥤ Type (max u v)))) :=
   { app m := levelTransformation L m
     naturality m n f := NatTrans.ext (funext (fun x => ((L.app x).naturality f))) }
 exact CategoryTheory.Functor.whiskerRight (CategoryTheory.Functor.whiskerRight g
     Functor.elementsFunctor) nerveFunctor

variable {m : SimplexOp}
set_option quotPrecheck false
private abbrev initialFiber (y : Simplex C m) := T.obj (y.obj ⟨0, Nat.succ_pos _⟩)

private def liftSimplex {m n} (c : Simplex C m) (x : (initialFiber (T := T) c).obj n) :
    Simplex ((level T n).Elements) m where
 obj i := Functor.elementsMk _ (c.obj i) (((level T n).map (c.map (homOfLE <| Fin.zero_le i))) x)
 map {i j} t := Functor.Elements.homMk (c.map t) (by change ((level T n).map (c.map t) (((level T n).map _) x) : _) = _; erw [← CategoryTheory.Functor.map_comp_apply, ← c.map_comp]; rfl)
 map_id x := Functor.Elements.hom_ext (c.map_id ..)
 map_comp g k := Functor.Elements.hom_ext (c.map_comp ..)

open Coproduct
set_option backward.isDefEq.respectTransparency false
private def splitSimplex {m n} (x : (flip (simplicialReplacement T)).obj m |>.obj n) :
    (obj (initialFiber (m := m) (T := T))).obj n :=
 (Sigma.mk (β := fun y : Simplex C m => ((T.obj (y.obj ⟨0, Nat.succ_pos _⟩)).obj n))
     ((x : Simplex ((level T n).Elements) m) ⋙ Functor.Elements.π _)
     ((x.obj ⟨0, Nat.succ_pos _⟩).2))

private lemma eqToHom_elements (k ℓ:(level T m).Elements)(e:k=ℓ): (eqToHom e).hom=eqToHom (show k.1=ℓ.1 from congr($e.1)):= by cases e; rfl

private lemma split_lift {m n} (c : Simplex C m) (x : (initialFiber (T := T) c).obj n) :
 splitSimplex (m := m) (n := n) (T := T) (liftSimplex c x) =
   (Sigma.mk (β := fun d : Simplex C m => (initialFiber (T := T) d).obj n) c x) := by
 refine Sigma.ext ?_ ?_
 · rfl
 apply heq_of_eq
 let k : Vertices m := ⟨0, Nat.succ_pos _⟩
 change ((level T n).map (c.map (homOfLE (Fin.zero_le k)))) x = x
 change ((level T n).map (c.map (𝟙 k))) x = _
 rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
 rfl

private lemma lift_split {m n} (x : (flip (simplicialReplacement T)).obj m |>.obj n) :
    liftSimplex (splitSimplex x).1 (splitSimplex x).2 = x := by
 let g := ((x : Simplex ((level T n).Elements) m) ⋙ Functor.Elements.π _)
 refine CategoryTheory.Functor.ext (fun i => ?_) ?_
 · refine CategoryTheory.Functor.Elements.ext _ _ rfl ?_
   change ((level T n).map (𝟙 _)) _ = _
   rw [CategoryTheory.Functor.map_id]; exact ((x.map (homOfLE (Fin.zero_le i))).map_val)
 intro i j f; apply Functor.Elements.hom_ext
 simp only [Functor.Elements.comp_hom, eqToHom_elements]; change (x.map f).hom=𝟙 _ ≫ ((x.map f).hom ≫ 𝟙 _); simp

open NerveSimplex _root_.CategoryTheory.Shrink in
def rowIso : (flip (simplicialReplacement T)).obj m ≅ obj (initialFiber (T := T) (m := m)) := by
 let p : (flip (simplicialReplacement T)).obj m ⟶ obj (initialFiber (T := T) (m := m)) :=
   {app := fun _=>↾fun x => splitSimplex x, naturality _ _ _ := rfl}
 haveI : IsIso p := by
   apply (NatTrans.isIso_iff_isIso_app p).mpr; intro n
   rw [isIso_iff_bijective]; refine ⟨fun x y h => ?_, fun ⟨c, x⟩ => ⟨_, split_lift c x⟩⟩
   exact (lift_split (m := m) (n := n) x).symm.trans
     ((congrArg (fun z:Σ d : Simplex C m, (initialFiber (T := T) d).obj n => liftSimplex z.1 z.2)
         h).trans (lift_split _))
 exact asIso p

lemma rowIso_natural (m) :
    (rowIso (T := T) (m := m)).hom ≫ map (fun c : Simplex C m => L.app
        (c.obj ⟨0, Nat.succ_pos _⟩)) = ((flipMap (replacementMap L)).app m ≫
        (rowIso (T := U) (m := m)).hom) := by
 ext1 n; apply ConcreteCategory.ext_apply; intro x; rfl

open KanTest

lemma weakEquiv_map (i : ∀ x, IsWeakEquiv (L.app x)) :
    IsWeakEquiv (RelativeDiagonal.map (replacementMap L)) := by
 have u : IsWeakEquiv (RelativeDiagonal.map (flipMap (replacementMap L))) :=
   weakEquiv_diagonal _ fun k => by
   apply IsWeakEquiv.of_after (NerveSimplex.weakEquiv_of_iso (rowIso (T := U)))
   rw [← rowIso_natural]; exact (NerveSimplex.weakEquiv_of_iso (rowIso (T := T))).comp (Coproduct.weakEquiv_map _ (fun a => i _))
 apply IsWeakEquiv.of_after (NerveSimplex.weakEquiv_of_iso (diagonalFlipIso _))
 rw [diagonalFlipIso_natural]; exact (NerveSimplex.weakEquiv_of_iso _).comp u

end HomotopyColimit

end

end OAI.AlgebraicTopology.SimplicialSet

namespace OAI.AlgebraicTopology.SimplicialSet.HomotopyColimit

open _root_.CategoryTheory Limits Simplicial SSet MonoidalCategory CartesianMonoidalCategory
 MonoidalClosed Opposite Function
open scoped Simplicial

noncomputable section

section
open KanTest Lifting
universe u v
variable {I : Type u} [Category.{v} I]
variable (X : SSet.{max u v})

private abbrev initialVertex (m : SimplexCategoryᵒᵖ) : Fin (m.unop.len+1) := ⟨0, Nat.succ_pos _⟩

variable (D : I⥤ SSet.{max u v})
/-- Inclusion of the parameter space along a constant chain. -/
def inclusion (i : I) : D.obj i⟶ hocolim D where
 app m := ↾fun x => (Functor.const _).obj ((level D m).elementsMk i x)
 naturality _ _ _ := rfl

private abbrev constantDiagram := (Functor.const I).obj X
local notation "♬" => hocolim (constantDiagram (I:=I) X)
local notation "ξ" => constantDiagram (I:=I) X
private abbrev constantSimplex {m : SimplexCategoryᵒᵖ} (x : X.obj m) (y : (nerve I).obj m) :
    ♬.obj m where
 obj i := (level ξ m).elementsMk (y.obj i) x
 map {_i _j} f := ⟨y.map f, rfl⟩
 map_id _i := CategoryTheory.Functor.Elements.Hom.ext (y.map_id _)
 map_comp _f _g := CategoryTheory.Functor.Elements.Hom.ext (y.map_comp ..)

private lemma constant_fiber_eq {m n : SimplexCategoryᵒᵖ}(l:m⟶n) (z:♬.obj m) : (z.obj (((SimplexCategory.toCat.map l.unop).toFunctor).obj (initialVertex n))).2=(z.obj (initialVertex m)).2 := ((z.map (homOfLE <| Fin.zero_le _)).map_val).symm

private lemma eqToHom_constElements {m:SimplexCategoryᵒᵖ}{x y:(level ξ m).Elements}(e:x=y):(eqToHom e).hom = eqToHom (show x.1=y.1 from congr($e.1)):= by cases e; rfl

def constantIso : hocolim (constantDiagram (I := I) X) ≅ (X ⊗ nerve I) where
 hom := { app := fun m =>↾fun z => ⟨(z.obj (initialVertex m)).2, z ⋙ Functor.Elements.π _⟩
          naturality := by
           intro m n f; apply ConcreteCategory.ext_apply; intro z
           apply Prod.ext
           · change X.map f ((z.obj _).2) = _
             rw [constant_fiber_eq]
             rfl
           rfl }
 inv := { app := fun m => ↾fun z => constantSimplex _ z.1 z.2 }
 hom_inv_id := by
   ext1 m; apply ConcreteCategory.ext_apply; intro z
   refine CategoryTheory.Functor.ext (fun i => ?_) ?_
   · refine CategoryTheory.Functor.Elements.ext _ _ rfl ?_; change (z.obj (initialVertex m)).2 = (z.obj i).2
     exact ((z.map (homOfLE <| Fin.zero_le i)).map_val)
   intro i j f; apply CategoryTheory.Functor.Elements.Hom.ext
   erw [Functor.Elements.comp_hom, Functor.Elements.comp_hom]
   erw [eqToHom_constElements, eqToHom_constElements]
   change (z.map f).hom=𝟙 _ ≫ (z.map f).hom ≫ 𝟙 _; simp
 inv_hom_id := rfl

end

open KanTest Lifting
universe u v
variable {I : Type u} [Category.{v} I]
variable (X : SSet.{max u v})

variable {D E : I⥤SSet.{max u v}}

def map (f : D⟶ E) : hocolim D ⟶ hocolim E := RelativeDiagonal.map (replacementMap f)

end

end OAI.AlgebraicTopology.SimplicialSet.HomotopyColimit

namespace OAI.AlgebraicTopology.SimplicialSet.HomotopyColimit

open _root_.CategoryTheory Simplicial SimplicialObject SSet Limits Opposite Function
open MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section

open KanTest NerveSimplex Coproduct Lifting
variable {I : Type} [Category.{0} I] {D : I⥤ SSet.{0}} {X : SSet.{0}}

def ofCocone (a : D ⟶ (Functor.const I).obj X) : hocolim D ⟶ X :=
  HomotopyColimit.map a ≫ (constantIso X).hom ≫ fst X _

end

end OAI.AlgebraicTopology.SimplicialSet.HomotopyColimit
