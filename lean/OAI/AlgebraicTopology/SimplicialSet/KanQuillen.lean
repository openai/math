import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import OAI.AlgebraicTopology.SimplicialSet.Diagonal
import OAI.AlgebraicTopology.SimplicialSet.Subdivision

/-!
Iteration of Ex gives a fibrant replacement for the Kan–Quillen model structure.
-/

namespace OAI.AlgebraicTopology.SimplicialSet.KanTest.Subdivision

open _root_.CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet
  SimplicialObject Function
open scoped Simplicial
noncomputable section
universe u

open Lifting
variable {A X Y B T D : SSet.{u}}

def mappingSpace (A X : SSet.{u}) : SSet.{u} where
 obj n := (A⊗stdSimplex.obj n.unop⟶ X)
 map f := ↾fun v => A ◁ stdSimplex.map f.unop ≫ v
 map_id _:=by apply ConcreteCategory.ext_apply; intro x; change _ ◁ stdSimplex.map (𝟙 _) ≫x=x; simp
 map_comp f g := by
   apply ConcreteCategory.ext_apply; intro v; change _ ◁ stdSimplex.map (_≫_)≫v = _ ◁ _≫ _ ◁ _≫ _; simp

namespace mappingSpace
variable (X)

def precomp (f : A⟶ B) : mappingSpace B X ⟶ mappingSpace A X where
 app _i := ↾fun t => f ▷ stdSimplex.obj _ ≫ t
 naturality _ _ _ := rfl

variable (A)

def constMap : X ⟶ mappingSpace A X where
 app m:=↾fun y => snd _ _≫ SSet.yonedaEquiv.symm y
 naturality i j f := by
    apply ConcreteCategory.ext_apply; intro t
    change snd _ _ ≫ (SSet.yonedaEquiv.symm (X.map f.unop.op t)) =
      A ◁ stdSimplex.map f.unop ≫snd _ _≫SSet.yonedaEquiv.symm t
    rw[←yonedaEquiv_symm_naturality_left (X := X) f.unop, ←Category.assoc]; rfl

variable {A}

variable (a : A _⦋0⦌)

def evalAt : mappingSpace A X⟶ X where
 app n := ↾fun F => SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const a) (𝟙 (stdSimplex.obj n.unop))≫F)
 naturality i j f := by
    apply ConcreteCategory.ext_apply; intro t
    change _ = X.map f.unop.op _
    erw [SSet.yonedaEquiv_naturality (X := X)]; rfl

variable {X}

lemma const_eval : constMap A X≫ evalAt X a=𝟙 _ := by
 apply NatTrans.ext;funext n;apply ConcreteCategory.ext_apply; intro t
 change SSet.yonedaEquiv ((lift (SSet.const a) (𝟙 (stdSimplex.obj n.unop))) ≫
     snd _ _≫ SSet.yonedaEquiv.symm t) = _
 rw[←Category.assoc, lift_snd, Category.id_comp, SSet.yonedaEquiv.apply_symm_apply]; rfl

lemma eval_const : evalAt X a≫ constMap A X = precomp X (SSet.const a : A⟶A) := by
 apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; intro v
 change snd _ _≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = _
 rw [Equiv.symm_apply_apply]; rfl

variable {a}

def precompHomotopy {f g : A⟶B} (h : SSet.Homotopy f g) :
    SSet.Homotopy (precomp X f) (precomp X g) := by
 let φ : mappingSpace B X ⊗ Interval ⟶ mappingSpace A X := {
    app k:=↾fun s => CartesianMonoidalCategory.lift ((A ◁ (SSet.yonedaEquiv.symm s.2)) ≫ h.h) (snd _ _) ≫ s.1
    naturality i j p := by
      apply ConcreteCategory.ext_apply; rintro ⟨s, t⟩
      change lift ((A ◁ SSet.yonedaEquiv.symm (Interval.map p.unop.op t)) ≫
          h.h) _≫(B ◁ stdSimplex.map p.unop ≫ s) = _
      rw[← yonedaEquiv_symm_naturality_left (X := Interval.{u}) p.unop]; rfl }
 refine {
    h := φ, h₀ := ?_, h₁ := ?_, rel := ?_ }
 · apply NatTrans.ext;funext j; apply ConcreteCategory.ext_apply; intro s
   change (lift ((A ◁ (SSet.yonedaEquiv.symm _)) ≫h.h) (snd _ _) ≫ s) = f ▷ _ ≫ s
   congr 1
   apply CartesianMonoidalCategory.hom_ext
   · rw [lift_fst]
     rw [show (A ◁ _) = fst A _ ≫ι₀ from rfl, Category.assoc, h.h₀, whiskerRight_fst]
   simp
 · apply NatTrans.ext;funext j; apply ConcreteCategory.ext_apply; intro s
   change (lift ((A ◁ (SSet.yonedaEquiv.symm _)) ≫h.h) (snd _ _) ≫ s) = g ▷ _ ≫ s
   congr 1
   apply CartesianMonoidalCategory.hom_ext
   · rw [lift_fst]; rw [show (A ◁ _) = fst A _ ≫ι₁ from rfl, Category.assoc, h.h₁, whiskerRight_fst]
   simp
 apply NatTrans.ext;funext n;apply ConcreteCategory.ext_apply;rintro ⟨⟨u, v⟩, w⟩; cases v

lemma homotopyEquiv_const {a : A _⦋0⦌} (h : SSet.Homotopy (𝟙 A) (SSet.const a)) :
    IsHomotopyEquiv (constMap A X) := by
 refine ⟨evalAt X a, ?_, ?_⟩
 · exact congrArg (Quot.mk _) (const_eval a)
 rw[eval_const]; exact (Quot.sound ⟨mappingSpace.precompHomotopy h⟩).symm

end mappingSpace

def exTensor (X Y : SSet.{u}) : ex X ⊗ ex Y⟶ex (X⊗Y) where
 app _i:=↾fun t => CartesianMonoidalCategory.lift t.1 t.2
 naturality _ _ _ := rfl

def exHomotopy {f g : X⟶Y} (H : SSet.Homotopy f g) : SSet.Homotopy (exMap f) (exMap g) := by
 let J := Interval.{u}
 let h := ex X ◁ exUnit J ≫ exTensor X J ≫ exMap H.h
 refine {
    h := h, h₀ := ?_, h₁ := ?_, rel := ?_ }
 · change ι₀≫h = exMap f
   rw [← H.h₀, exMap_comp]; rfl
 · change ι₁≫ h = exMap g; rw [← H.h₁, exMap_comp]; rfl
 apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; rintro ⟨⟨v, d⟩, t⟩; cases d

lemma homotopyEquiv_exMap {i : X ⟶Y} (h : IsHomotopyEquiv i) : IsHomotopyEquiv (exMap i) := by
 rcases h with ⟨u, a, d⟩
 let κ{Z : SSet.{u}} : HomotopyClasses Z Z→ HomotopyClasses (ex Z) (ex Z) :=
   Quot.map exMap (fun _ _ ⟨h⟩ => ⟨exHomotopy h⟩)
 exact ⟨exMap u, congrArg κ a, congrArg κ d⟩

namespace mappingSpace
variable (i : SimplexCategory)
open Classical

private def topFace : (sdSimplex.{u} i).obj (Opposite.op ⦋0⦌) :=
  ULift.up (OrderHom.const _ (⟨Finset.univ, Finset.univ_nonempty⟩ : Face i))

private def subdivisionContraction :
    SSet.Homotopy (𝟙 _) (SSet.const (topFace.{u} i) : sdSimplex i⟶sdSimplex i) := by
 let u : Face i→o Face i := OrderHom.id
 let p : Face i := ⟨Finset.univ, Finset.univ_nonempty⟩
 let v : Face i→o Face i := OrderHom.const _ p
 have h : u ≤ v := fun y => Finset.subset_univ _
 refine { h := orderNerve.cylinderMap u v h, h₀ := ?_, h₁ := ?_, rel := ?_ }
 · exact orderNerve.cylinderMap_zero u v h
 · exact orderNerve.cylinderMap_one u v h
 apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; rintro ⟨⟨v, d⟩, t⟩; cases d

def lastVertexPoint : (stdSimplex.obj i).obj (Opposite.op ⦋0⦌) :=
  SSet.stdSimplex.objEquiv.symm (.mk (OrderHom.const _ (Fin.last _)))

private def simplexToOrderNerve {n : SimplexCategoryᵒᵖ} (s : (stdSimplex.{u}.obj i).obj n) :
    (orderNerve.{u} (Vertex i)).obj n :=
  ⟨(stdSimplex.objEquiv s).toOrderHom⟩

private def simplexOrderNerveIso : stdSimplex.{u}.obj i ≅ orderNerve (Vertex i) where
 hom := {
   app _n:=↾fun s => simplexToOrderNerve i s
   naturality _ _ _ := rfl }
 inv := {
   app _n:=↾fun s => SSet.stdSimplex.objEquiv.symm (.mk s.down)
   naturality _ _ _ := rfl }
 hom_inv_id := rfl
 inv_hom_id := rfl

def simplexContraction (m : SimplexCategory) :
    SSet.Homotopy (𝟙 _) (SSet.const (lastVertexPoint.{u} m) :
        stdSimplex.obj m⟶stdSimplex.obj m) := by
 let f : OrderHom (Vertex m) (Vertex m) := OrderHom.id
 let p := Fin.last m.len
 let v : Vertex m→o Vertex m := OrderHom.const _ p
 have g : f ≤ v := fun z => Fin.le_last ..
 refine { h := (simplexOrderNerveIso m).hom ▷ Interval ≫ orderNerve.cylinderMap f v g≫ (simplexOrderNerveIso m).inv, h₀ := ?_, h₁ := ?_, rel := ?_ }
 · rw [← Category.assoc, ι₀_comp, Category.assoc, ← Category.assoc (ι₀), KanHomotopy.endpoint_zero, orderNerve.cylinderMap_zero]; rw [show orderNerveMap f = 𝟙 _ from rfl, Category.id_comp]; exact Iso.hom_inv_id (simplexOrderNerveIso m)
 · rw [← Category.assoc, ι₁_comp, Category.assoc, ← Category.assoc (ι₁), KanHomotopy.endpoint_one, orderNerve.cylinderMap_one];rfl
 apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; rintro ⟨⟨v, d⟩, t⟩; cases d

lemma homotopyEquiv_subdivision_const : IsHomotopyEquiv (constMap (sdSimplex i) X) :=
  homotopyEquiv_const (subdivisionContraction i)

lemma homotopyEquiv_simplex_const : IsHomotopyEquiv (constMap (stdSimplex.obj i) X) :=
  homotopyEquiv_const (simplexContraction i)

end mappingSpace

end

end OAI.AlgebraicTopology.SimplicialSet.KanTest.Subdivision

namespace OAI.AlgebraicTopology.SimplicialSet.KanTest.Subdivision.ExComparison

open _root_.CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  SimplicialObject Function
open scoped Simplicial
noncomputable section
universe u

open Lifting Opposite
variable (X : SSet.{u})

def constantRows := ((Functor.const SimplexCategoryᵒᵖ).obj X).flip

def simplexMappingSpaces : SimplicialObject SSet.{u} where
 obj i := mappingSpace (stdSimplex.obj i.unop) X
 map f := mappingSpace.precomp X (stdSimplex.map f.unop)
 map_id j:= by change mappingSpace.precomp X (stdSimplex.map (𝟙 _))=_; rw[CategoryTheory.Functor.map_id]; rfl
 map_comp _ _ := rfl

def subdivisionMappingSpaces : SimplicialObject SSet.{u} where
 obj i := mappingSpace (sdSimplex i.unop) X
 map f := mappingSpace.precomp X (sdMap f.unop)
 map_id j:= by change mappingSpace.precomp X (sdMap (𝟙 _))=_; rw [sdMap_id]; rfl
 map_comp f g:= by change mappingSpace.precomp X (sdMap (g.unop≫f.unop))=_; rw [sdMap_comp];rfl

def preLastVertex : simplexMappingSpaces X⟶ subdivisionMappingSpaces X where
 app i := mappingSpace.precomp X (lastVertex i.unop)
 naturality n m f := by
   apply NatTrans.ext;funext i;apply ConcreteCategory.ext_apply; intro t
   change stdSimplex.obj n.unop ⊗ stdSimplex.obj i.unop ⟶ X at t
   exact congrArg (fun k : sdSimplex m.unop ⟶ stdSimplex.obj n.unop =>
     k ▷ stdSimplex.obj i.unop ≫ t) (lastVertex_natural f.unop).symm

theorem weakEquiv_preLastVertex (i : SimplexCategoryᵒᵖ) :
    IsWeakEquiv ((preLastVertex X).app i) := by
 refine IsWeakEquiv.of_before (weakEquiv_of_homotopyEquiv
     (mappingSpace.homotopyEquiv_simplex_const i.unop)) ?_
 have q := weakEquiv_of_homotopyEquiv (X := X) (mappingSpace.homotopyEquiv_subdivision_const i.unop)
 change IsWeakEquiv (_ ≫ mappingSpace.precomp X (lastVertex i.unop))
 rwa [show mappingSpace.constMap (stdSimplex.obj i.unop) X ≫ mappingSpace.precomp X
     (lastVertex i.unop) = mappingSpace.constMap _ X from rfl]

open _root_.CategoryTheory.CartesianMonoidalCategory

def simplexConstant : constantRows X ⟶ simplexMappingSpaces X where
 app i := {
    app j := ↾fun t : X.obj i => fst _ _≫ yonedaEquiv.symm t
    naturality _ _ _ := rfl }
 naturality m n f := by
   apply NatTrans.ext;funext i; apply ConcreteCategory.ext_apply; intro x
   change fst _ _≫ SSet.yonedaEquiv.symm (X.map f.unop.op _) = _
   erw [← SSet.yonedaEquiv_symm_naturality_left f.unop]; rfl

def subdivisionConstant : constantRows (ex X) ⟶ subdivisionMappingSpaces X where
 app _i := { app _j:=↾fun x => fst _ _≫ x,
              naturality _ _ _ := rfl }
 naturality _ _ _ := rfl

def unitMap : constantRows X ⟶ constantRows (ex X) where
 app i :=  {app _ := (exUnit X).app i, naturality _ _ _ := rfl}
 naturality _ _ f := NatTrans.ext (funext fun _ => (exUnit X).naturality f)

private abbrev σ {A B : SSet.{u}} := (β_ A B).hom

def flippedSimplexIso (i : SimplexCategoryᵒᵖ) :
    (simplexMappingSpaces X).flip.obj i ≅ mappingSpace (stdSimplex.obj i.unop) X where
 hom := {
   app k := ↾fun t : (simplexMappingSpaces X).flip.obj i |>.obj k => σ ≫ t
   naturality k l f := rfl }
 inv := {
   app k := ↾ fun t : (mappingSpace (stdSimplex.obj i.unop) X).obj k => σ ≫ t
   naturality k l f := rfl }

lemma flipped_simplexConstant (i : SimplexCategoryᵒᵖ) :
    ((flipFunctor _ _ _).map (simplexConstant X)).app i ≫ (flippedSimplexIso X i).hom =
      mappingSpace.constMap _ _ := rfl

section
variable {X} {A Y Z : SSet.{u}}

def curryMap (f : A⊗Y⟶X) : A ⟶mappingSpace Y X where
 app i := ↾fun x => σ (A := Y) (B := stdSimplex.obj i.unop)≫ ((SSet.yonedaEquiv.symm x)▷Y)≫f
 naturality m n u := by
    apply ConcreteCategory.ext_apply; intro p; change σ ≫ (SSet.yonedaEquiv.symm (A.map u.unop.op p)) ▷ Y ≫ f = _
    rw [←SSet.yonedaEquiv_symm_naturality_left u.unop];rfl

def uncurryMap (g : A⟶mappingSpace Y X) : A⊗Y ⟶ X where
 app i := ↾fun v => SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.yonedaEquiv.symm v.2) (𝟙 _) ≫ (g.app i v.1))
 naturality m n u := by
    apply ConcreteCategory.ext_apply; rintro ⟨s, t⟩
    change SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm (Y.map u.unop.op t)) (𝟙 _)≫
        (g.app n (A.map u s))) = X.map u.unop.op _
    erw [SSet.yonedaEquiv_naturality (X := X), naturality_apply, ←SSet.yonedaEquiv_symm_naturality_left u.unop];rfl

lemma uncurry_curry (f : A ⊗Y⟶X) : uncurryMap (curryMap f) = f := by
 apply NatTrans.ext;funext i;apply ConcreteCategory.ext_apply;rintro ⟨s, t⟩;rcases i with ⟨⟨k⟩⟩
 change SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm t) (𝟙 _)≫ (curryMap f).app _ s) = f.app _ _
 have h :
     lift (SSet.yonedaEquiv.symm s) (SSet.yonedaEquiv.symm t) = SSet.yonedaEquiv.symm
       (show (A⊗Y) _⦋k⦌ from (s, t)) := rfl
 change SSet.yonedaEquiv (_ ≫ σ ≫ _ ▷ Y≫ f) = _
 rw [←Category.assoc _ _ f];
 convert SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm (show (A⊗Y) _⦋k⦌ from (s, t))) f using 1
 · rfl
 all_goals (first|rfl| rw[Equiv.apply_symm_apply])

lemma uncurry_natural (g : A⟶mappingSpace Y X) (z : Z⟶A) :
    uncurryMap (z≫g) = z ▷ Y≫ uncurryMap g := rfl

lemma uncurry_yoneda {m : SimplexCategoryᵒᵖ} (g : mappingSpace Y X|>.obj m) :
    uncurryMap (SSet.yonedaEquiv.symm g) = σ (A := stdSimplex.obj m.unop) (B := Y)≫g := by

 have h : curryMap (σ (A := stdSimplex.obj m.unop) (B := Y)≫g) = SSet.yonedaEquiv.symm g := by
    apply SSet.yonedaEquiv.injective; erw [Equiv.apply_symm_apply]
 rw [← h]; exact uncurry_curry _

theorem curry_uncurry (g : A⟶mappingSpace Y X) : curryMap (uncurryMap g) = g := by
 apply NatTrans.ext; funext m; apply ConcreteCategory.ext_apply; intro d
 let p : stdSimplex.obj m.unop ⟶ A := SSet.yonedaEquiv.symm d
 change σ (A := Y) (B := _) ≫ p ▷ Y ≫ uncurryMap g = g.app m d
 have r : p≫g = SSet.yonedaEquiv.symm (g.app m d) := SSet.yonedaEquiv_symm_comp d g
 have h := (congrArg uncurryMap r).trans (uncurry_yoneda (g.app m d))
 exact (congrArg (fun t => σ (A := Y) (B := stdSimplex.obj m.unop) ≫ t) h).trans
   (SymmetricCategory.symmetry_assoc _ _ _)

lemma curry_natural (f : A⊗Y⟶X) (u : Z⟶A) : u≫curryMap f = curryMap (u ▷ Y≫f) := by
 rw [←uncurry_curry f, uncurry_curry]
 apply NatTrans.ext; funext n;apply ConcreteCategory.ext_apply; intro d
 change σ (A := Y) (B := _)≫ (SSet.yonedaEquiv.symm (u.app n d)) ▷ Y≫ f = σ ≫
   (SSet.yonedaEquiv.symm d) ▷ Y≫u ▷ Y≫f
 rw[← SSet.yonedaEquiv_symm_comp]; rfl

end

def flippedSubdivisionIso (i : SimplexCategoryᵒᵖ) :
    (subdivisionMappingSpaces X).flip.obj i ≅ ex (mappingSpace (stdSimplex.obj i.unop) X) where
 hom := {
   app k := ↾fun f : (subdivisionMappingSpaces X).flip.obj i|>.obj k => curryMap f
   naturality k l g := by
      apply ConcreteCategory.ext_apply; intro t
      exact (ExComparison.curry_natural t _).symm }
 inv := {
   app k := ↾fun f : sdSimplex k.unop⟶mappingSpace (stdSimplex.obj i.unop) X => uncurryMap f
   naturality _ _ _ := rfl }
 hom_inv_id := by
    apply NatTrans.ext; funext k; apply ConcreteCategory.ext_apply; intro t; exact uncurry_curry _
 inv_hom_id := by
    apply NatTrans.ext; funext k; apply ConcreteCategory.ext_apply; intro t; exact curry_uncurry _

lemma flipped_subdivisionConstant (i : SimplexCategoryᵒᵖ) :
    ((flipFunctor _ _ _).map (subdivisionConstant X)).app i≫ (flippedSubdivisionIso X i).hom =
      exMap (mappingSpace.constMap _ _) := by
 apply NatTrans.ext;funext k;apply ConcreteCategory.ext_apply; intro z
 change curryMap ((fst _ _ ≫ z) : sdSimplex k.unop⊗stdSimplex.obj i.unop⟶ X) = z ≫
   mappingSpace.constMap _ _
 rw[← curry_uncurry (z≫_)]
 congr 1
 erw[uncurry_natural]
 suffices h:uncurryMap (mappingSpace.constMap (stdSimplex.obj i.unop) X)=fst _ _ by rw [h]; exact (whiskerRight_fst _ _).symm
 apply NatTrans.ext;funext l;apply ConcreteCategory.ext_apply;rintro ⟨s, t⟩;
 change SSet.yonedaEquiv (_ ≫ snd _ _≫ SSet.yonedaEquiv.symm s) = _
 rw [← Category.assoc, lift_snd, Category.id_comp]; exact SSet.yonedaEquiv.apply_symm_apply s

variable {X}

private lemma weakEquiv_of_iso {A B : SSet.{u}} (f : A⟶ B) [IsIso f] : IsWeakEquiv f :=
  weakEquiv_of_homotopyEquiv ⟨inv f, congrArg (Quot.mk _) (by simp), congrArg (Quot.mk _) (by simp)⟩

section
variable {D T : SimplicialObject SSet.{u}}

def diagonalFlipIso (T : SimplicialObject SSet.{u}) : Lifting.diagonal T ≅ Lifting.diagonal T.flip where
 hom := {
   app i := 𝟙 _
   naturality m n f:= by apply ConcreteCategory.ext_apply; intro x; exact ConcreteCategory.congr_hom ((T.map f).naturality f) x }
 inv := {
   app i := 𝟙 _
   naturality m n f:= by apply ConcreteCategory.ext_apply; intro x; exact ConcreteCategory.congr_hom ((T.map f).naturality f).symm x }

lemma diagonalFlipIso_natural (F : D⟶T) :
    RelativeDiagonal.map F≫ (diagonalFlipIso T).hom = (diagonalFlipIso D).hom ≫
      RelativeDiagonal.map ((flipFunctor _ _ _).map F) := rfl

lemma weakEquiv_diagonal_of_columns (F : D ⟶ T) (h : ∀ k : ℕ,
      IsWeakEquiv (((flipFunctor _ _ _).map F).app (Opposite.op ⦋k⦌))) :
    IsWeakEquiv (RelativeDiagonal.map F) := by
 apply IsWeakEquiv.of_after (weakEquiv_of_iso (diagonalFlipIso T).hom); rw[diagonalFlipIso_natural]; exact IsWeakEquiv.comp (weakEquiv_of_iso _) (weakEquiv_diagonal _ h)

end
variable (X)

lemma weakEquiv_diagonal_unitMap : IsWeakEquiv (RelativeDiagonal.map (unitMap X)) := by
 have a : IsWeakEquiv (RelativeDiagonal.map (simplexConstant X)) :=
   weakEquiv_diagonal_of_columns (simplexConstant X) (fun k => by
    refine IsWeakEquiv.of_after (weakEquiv_of_iso (flippedSimplexIso _ _).hom) ?_; rw[flipped_simplexConstant]; exact weakEquiv_of_homotopyEquiv (mappingSpace.homotopyEquiv_simplex_const _))
 have b :=
   IsWeakEquiv.comp a (weakEquiv_diagonal (preLastVertex X) fun i => weakEquiv_preLastVertex X _)
 have c : IsWeakEquiv (RelativeDiagonal.map (subdivisionConstant X)) :=
   weakEquiv_diagonal_of_columns _ fun k => by
    apply IsWeakEquiv.of_after (weakEquiv_of_iso (flippedSubdivisionIso X _).hom); erw[flipped_subdivisionConstant X]; exact weakEquiv_of_homotopyEquiv (homotopyEquiv_exMap (mappingSpace.homotopyEquiv_simplex_const _))
 exact IsWeakEquiv.of_after c (by
   rw [show RelativeDiagonal.map (unitMap X)≫RelativeDiagonal.map (subdivisionConstant X) = RelativeDiagonal.map (simplexConstant X)≫RelativeDiagonal.map (preLastVertex X) from rfl]; exact b)

def diagonalConstantIso : Lifting.diagonal (constantRows X) ≅ X where
 hom := {app n := 𝟙 _, naturality _ _ _ := rfl}
 inv := {app n := 𝟙 _, naturality _ _ _ := rfl}

lemma weakEquiv_exUnit : IsWeakEquiv (exUnit X) := by
 rw [show exUnit X = (diagonalConstantIso X).inv≫RelativeDiagonal.map
     (unitMap X) ≫(diagonalConstantIso _).hom from rfl]
 exact (weakEquiv_of_iso _).comp ((weakEquiv_diagonal_unitMap X).comp (weakEquiv_of_iso _))

end

end OAI.AlgebraicTopology.SimplicialSet.KanTest.Subdivision.ExComparison

namespace OAI.AlgebraicTopology.SimplicialSet.KanTest.Subdivision

open _root_.CategoryTheory Limits SSet HomotopicalAlgebra MonoidalCategory SimplicialObject Function
open SSet.modelCategoryQuillen CartesianMonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u

open Lifting Classical
namespace ExInfinity

variable {i : SimplexCategory}

def initialSegment (t : Vertex i) : Face i :=
  ⟨Finset.univ.filter (· ≤ t), t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩

lemma max_initialSegment (t : Vertex i) : Face.max (initialSegment t) = t :=
 le_antisymm ((Finset.mem_filter.mp ((initialSegment t).max_mem)).2)
   (Face.le_max (show t ∈ (initialSegment t).val from Finset.mem_filter.mpr ⟨Finset.mem_univ _,
         le_rfl⟩))

def lastVertexSection (i : SimplexCategory) : stdSimplex.obj i⟶ sdSimplex.{u} i where
 app _k:=↾fun t => ULift.up ({toFun := initialSegment, monotone' := fun a b h => (show (initialSegment a).val ⊆ (initialSegment b).val from fun _i t => Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp t).2 h⟩) : Vertex i→o Face i }.comp (stdSimplex.objEquiv t).toOrderHom)
 naturality _ _ _ := rfl

lemma lastVertexSection_comp (i : SimplexCategory) : lastVertexSection.{u} i≫ lastVertex i=𝟙 _ := by
 apply NatTrans.ext;funext k; apply ConcreteCategory.ext_apply; intro x;apply stdSimplex.objEquiv.injective
 apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro i; exact max_initialSegment ((stdSimplex.objEquiv x).toOrderHom i)

instance (i : SimplexCategory) : Epi (lastVertex.{u} i) := epi_of_epi_fac (lastVertexSection_comp i)

instance mono_exUnit (X : SSet.{u}) : Mono (exUnit X) := by
 rw[NatTrans.mono_iff_mono_app]; intro i
 rw[mono_iff_injective]; intro x y h
 apply SSet.yonedaEquiv.symm.injective
 exact (cancel_epi _).mp (show lastVertex i.unop≫ _ = _ from h)

variable {A X Y Z : SSet.{u}}

private abbrev preservesColimit_of_finite (X : SSet.{u}) [X.Finite] (D : ℕ ⥤ SSet.{u}) :
    PreservesColimit D (coyoneda.obj (Opposite.op X)) := by
 let :=
   preservesSmallestFilteredColimits_of_preservesFilteredColimits
     (F := coyoneda.obj (Opposite.op X))
 infer_instance
/-- Maps from finite simplicial sets into a sequential colimit factor through a finite stage. -/
private lemma exists_factorization [X.Finite] (D : ℕ ⥤ SSet.{u}) (f : X⟶colimit D) :
    ∃ (j : ℕ)(p : X⟶ D.obj j), p≫ colimit.ι D j = f := by
 let := preservesColimit_of_finite X D
 exact exists_hom_of_preservesColimit_coyoneda (colimit.isColimit D) f

private lemma eventually_eq [X.Finite] (D : ℕ ⥤ SSet.{u}) (i j : ℕ) (f : X⟶D.obj i) (g : X⟶ D.obj j)
    (h : f≫colimit.ι D i = g≫colimit.ι D j) :
    ∃(k : ℕ) (u : i⟶k)(v : j⟶k), f≫ D.map u = g≫D.map v := by
 let := preservesColimit_of_finite X D
 exact exists_eq_of_preservesColimit_coyoneda (colimit.isColimit D) f g h

lemma fibration_colimMap {D E : ℕ⥤SSet.{u}} (p : D⟶ E) (d : ∀n, Fibration (p.app n)) :
    Fibration (colimMap p) := by
 rw[modelCategoryQuillen.fibration_iff]; intro A B i h; rw[J, MorphismProperty.iSup_iff] at h
 obtain ⟨k, ⟨u⟩⟩ := h
 constructor; intro f g sq; obtain ⟨n, U, rfl⟩ := exists_factorization D f; obtain ⟨m, V, rfl⟩ := exists_factorization E g
 let j := max n m
 let a : n⟶ j := homOfLE (le_max_left ..); let b : m⟶j := homOfLE (le_max_right ..)
 let W := U ≫ D.map a
 let H := V ≫ E.map b
 have w : (W ≫ p.app j)≫ colimit.ι E j = ((horn _ u).ι ≫ H)≫ colimit.ι E j := by
   unfold W H
   rw [Category.assoc, Category.assoc, ←Category.assoc (D.map a), p.naturality a]
   simp only [Category.assoc, colimit.w]
   rw [←ι_colimMap p, ← Category.assoc]
   exact sq.w

 obtain ⟨i, c, e, kappa⟩ := eventually_eq E j j _ _ w
 obtain rfl := Subsingleton.elim c e
 let F := W≫ D.map c
 let G := H≫ E.map c
 have α : CommSq F (horn.{u} _ u).ι (p.app i) G := by
    constructor; unfold F G; rw [Category.assoc, p.naturality, ← Category.assoc, kappa, Category.assoc]
 let := d i
 refine CommSq.HasLift.mk' ⟨α.lift≫colimit.ι _ i, ?_, ?_⟩
 · rw[←Category.assoc, α.fac_left]
   simp only [F, W, Category.assoc, colimit.w]
 rw[Category.assoc, ι_colimMap, ← Category.assoc, α.fac_right]; simp only [G, H, Category.assoc, colimit.w]

variable (X)

def stage : ℕ → SSet.{u} | 0=>X | n+1=> ex (stage n)

def sequence : ℕ ⥤ SSet.{u} := Functor.ofSequence (X := stage X) (fun i => exUnit (stage X i))

def exInfinity := colimit (sequence X)

def unit : X ⟶ exInfinity X := colimit.ι (sequence X) 0

private lemma sequence_succ (n : ℕ) :
    (sequence X).map (homOfLE (Nat.le_add_right n 1)) = exUnit (stage X n) :=
  Functor.ofSequence_map_homOfLE_succ _ n

theorem weakEquiv_unit : IsWeakEquiv (unit X) := by
 apply weakEquiv_of_kanLLP; apply MorphismProperty.transfiniteCompositionsOfShape_le KanLLP ℕ (unit X)
 refine ⟨{ F := sequence X, isoBot := Iso.refl _, incl := (colimit.cocone (sequence X)).ι, isColimit := colimit.isColimit _, fac := rfl, map_mem := ?_ }⟩
 intro i h; change KanLLP ((sequence X).map (homOfLE (Nat.le_add_right i 1))); rw[sequence_succ X]
 let := mono_exUnit (stage X i); exact @kanLLP_of_weakEquiv _ _ _ (mono_exUnit _) (ExComparison.weakEquiv_exUnit _)

private instance lifting_horn (k : ℕ) (e : Fin (k+2)) :
    HasLiftingProperty (horn.{u} (k+1) e).ι (terminal.from (exInfinity X)) := by
 constructor; intro f g sq
 obtain ⟨n, U, rfl⟩ := exists_factorization (sequence X) f
 let a := homOfLE (n.le_add_right 1)
 let W := U ≫ (sequence X).map a
 let h : Δ[k+1] ⟶colimit (sequence X) :=
   SSet.yonedaEquiv.symm (hornFiller e W)≫ colimit.ι (sequence X) (n+2)
 refine CommSq.HasLift.mk' ⟨h, ?_, Subsingleton.elim ..⟩
 have j := hornFiller_restrict e W
 unfold h;erw [←Category.assoc, ← j]
 erw[show exUnit (ex _) = (sequence X).map (homOfLE ((n+1).le_add_right 1)) from (sequence_succ X (n+1)).symm];unfold W;erw[Category.assoc, colimit.w, Category.assoc, colimit.w];rfl

instance kanComplex : KanComplex (exInfinity X) := by
 change IsFibrant (exInfinity X)
 rw [isFibrant_iff, modelCategoryQuillen.fibration_iff]
 intro U V i h; rw[J, MorphismProperty.iSup_iff] at h
 rcases h with ⟨k, ⟨e⟩⟩; infer_instance

variable {X}

def stageMap (f:X⟶Y):(n : ℕ)→(sequence X).obj n ⟶ (sequence Y).obj n | 0=> f | n+1=>exMap (stageMap f n)

instance {f : X⟶Y}[Fibration f] (n : ℕ) : Fibration (stageMap f n) := by
 induction n with
 | zero=> exact inferInstanceAs (Fibration f)
 | succ n h=> exact @fibration_exMap _ _ (stageMap f n) h

def sequenceMap (f : X⟶Y) : sequence X⟶sequence Y :=
  NatTrans.ofSequence (stageMap f)
    (fun n => by rw[sequence_succ X, sequence_succ Y];exact (exUnit_natural (stageMap f n)).symm)

def map (f : X⟶Y) : exInfinity X⟶ exInfinity Y := colimMap (sequenceMap f)

lemma unit_natural (f : X⟶Y) : unit X≫ map f = f≫ unit Y := ι_colimMap (sequenceMap f) 0

instance fibration_map (p : X⟶Y)[Fibration p] : Fibration (map p) :=
  fibration_colimMap _ (fun n => inferInstanceAs (Fibration (stageMap p n)))

open Limits

lemma isPullback_exMap {t : X⟶Z} {u : A⟶X} {v : A⟶Y} {j : Y⟶ Z} (p : IsPullback u v t j) :
    IsPullback (exMap u) (exMap v) (exMap t) (exMap j) := by
 apply IsPullback.of_forall_isPullback_app; intro k; exact p.map (coyoneda.obj (Opposite.op (sdSimplex k.unop)))

lemma isPullback_map {t : X⟶Z} {u : A⟶X} {v : A⟶Y} {j : Y⟶ Z} (p : IsPullback u v t j) :
    IsPullback (map u) (map v) (map t) (map j) := by
 have q : IsPullback (sequenceMap u) (sequenceMap v) (sequenceMap t) (sequenceMap j) := by
   apply IsPullback.of_forall_isPullback_app; intro n; change IsPullback (stageMap u n) (stageMap v n) (stageMap t n) (stageMap j n)
   induction n with | zero=> exact p | succ n h=> exact isPullback_exMap h
 let : PreservesLimitsOfShape WalkingCospan (colim : (ℕ⥤ SSet.{u}) ⥤ _) :=
   inferInstanceAs (PreservesLimitsOfShape WalkingCospan (colim : (ℕ⥤_⥤_)⥤_))
 exact q.map colim

end ExInfinity

end

end OAI.AlgebraicTopology.SimplicialSet.KanTest.Subdivision

namespace OAI.AlgebraicTopology.SimplicialSet.KanTest

open _root_.CategoryTheory Limits Simplicial SimplicialObject SSet MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial

universe u
open Subdivision.ExInfinity
variable {A X Y Z : SSet.{u}}

namespace IsWeakEquiv
open Lifting

lemma isHomotopyEquiv {X Y : SSet.{u}} (i : X⟶Y) [KanComplex X][KanComplex Y] (h : IsWeakEquiv i) :
    IsHomotopyEquiv i := by
 obtain ⟨t, g⟩ := (h X inferInstance).2 (Quot.mk _ (𝟙 X)); obtain ⟨j, rfl⟩ := Quot.exists_rep t
 refine ⟨j, g, (h Y inferInstance).1 ?_⟩
 change Quot.mk _ (i≫ j≫i) = Quot.mk _ (i≫𝟙 Y)
 have u := congrArg (postcompose i) g
 change Quot.mk _ ((i≫j)≫i) = Quot.mk _ ((𝟙 X)≫i) at u
 rwa [Category.assoc, Category.id_comp, ← Category.comp_id i] at u

lemma iff_kanReplacement {i : X⟶Y} : IsWeakEquiv i ↔ IsWeakEquiv (map i) := by
 constructor
 · intro h; apply IsWeakEquiv.of_before (Subdivision.ExInfinity.weakEquiv_unit X)
   rw[unit_natural]; exact IsWeakEquiv.comp h (Subdivision.ExInfinity.weakEquiv_unit _)
 intro v; refine IsWeakEquiv.of_after (Subdivision.ExInfinity.weakEquiv_unit Y) ?_; rw[← unit_natural i]; exact IsWeakEquiv.comp (Subdivision.ExInfinity.weakEquiv_unit _) v

lemma iff_kanReplacement_homotopyEquiv {i : X⟶Y} : IsWeakEquiv i ↔ IsHomotopyEquiv (map i) := by
 rw[iff_kanReplacement]; exact ⟨isHomotopyEquiv _, weakEquiv_of_homotopyEquiv⟩

theorem pullback {p : X⟶Y}[Fibration p] {i : A⟶Y} {l : Z⟶X} {r : Z⟶ A} (s : IsPullback l r p i)
    (h : IsWeakEquiv i) :
    IsWeakEquiv l := by
 apply iff_kanReplacement.mpr
 let S := isPullback_map s
 rw[← S.isoPullback_hom_fst]
 exact IsWeakEquiv.comp (weakEquiv_of_homotopyEquiv ⟨S.isoPullback.inv,
       congrArg (Quot.mk _) (Iso.hom_inv_id _), congrArg (Quot.mk _) (Iso.inv_hom_id _)⟩)
   (weakEquiv_pullback_fst _ _ (iff_kanReplacement_homotopyEquiv.mp h))

end IsWeakEquiv

end OAI.AlgebraicTopology.SimplicialSet.KanTest

namespace OAI.AlgebraicTopology.SimplicialSet.KanTest

open _root_.CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  SimplicialObject Function
open scoped Simplicial
noncomputable section
universe u

open Subdivision Subdivision.ExInfinity IsWeakEquiv Lifting HomotopicalAlgebra Classical
open modelCategoryQuillen
variable {A X Y B Z : SSet.{u}}

namespace KanModel

private lemma homotopyEquiv_of_monoRLP {p : X⟶Y} (h : MonoRLP p) : IsHomotopyEquiv p := by
 let A : (⊥ : Y.Subcomplex)=⊥:=rfl
 obtain ⟨s, -, i⟩ := exists_lift p h (⊥:Y.Subcomplex).ι
       (f := Subcomplex.isInitialBot.to X) (g := 𝟙 Y) ⟨Subsingleton.elim ..⟩
 have m: p≫s≫p=p:= by simp [i]
 refine ⟨s, Quot.sound ?_, congrArg (Quot.mk _) i⟩

 let d := X ◁ endpoints.{u}.ι
 have : Mono d := by
   rw [NatTrans.mono_iff_mono_app]
   intro n
   rw [mono_iff_injective]
   rintro ⟨x, a⟩ ⟨y, b⟩ k; change ((x, a.val) : ((X ⊗ Δ[1]).obj n)) = (y, b.val) at k
   apply Prod.ext
   · exact congrArg (fun v : (X ⊗ Δ[1]).obj n => v.1) k
   apply Subtype.ext; exact congrArg (fun v : (X ⊗ Δ[1]).obj n => v.2) k
 let D := endpointMap (p ≫ s) (𝟙 X)
 have C : CommSq D d p (fst X Δ[1] ≫ p) := by
   constructor; rw [show D = endpointMap (p≫s) _ from rfl, endpointMap_comp, Category.assoc p, i, Category.comp_id]; simp [endpointMap_self, d]
 obtain ⟨L, a, b⟩ := exists_lift _ h d C
 refine ⟨?_⟩
 refine { h := L, h₀ := ?_, h₁ := ?_, rel := ?_ }
 · change ι₀ ≫ L = p≫s
   rw [KanHomotopy.endpoint_zero, endpoint_factors, Category.assoc]
   let o : (sourceVertex.{u} : SSet) ⟶ (endpoints : SSet) :=
     Subcomplex.homOfLE (show sourceVertex ≤ endpoints from le_sup_left)
   have U : X ◁ sourceVertex.ι ≫ L=fst X (sourceVertex:SSet) ≫ p ≫ s := calc
    _ = X ◁ o ≫ d ≫ L := rfl
    _ = _ := by rw [a]; exact endpointMap_source ..
   rw [U]
   simp
 · change ι₁ ≫ L = 𝟙 X
   rw [KanHomotopy.endpoint_one, endpoint_factors, Category.assoc]
   let o : (targetVertex.{u} : SSet) ⟶ (endpoints : SSet) :=
     Subcomplex.homOfLE (show targetVertex ≤ endpoints from le_sup_right)
   have U : X ◁ targetVertex.ι ≫ L=fst X (targetVertex:SSet) ≫ 𝟙 X := calc
    _ = X ◁ o ≫ d ≫ L := rfl
    _ = _ := by rw [a]; exact endpointMap_target ..
   rw [U]
   simp
 apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; rintro ⟨⟨u, a⟩, j⟩; exact False.elim (Set.notMem_empty u a)

lemma monoRLP_of_kan_target {p : X⟶Y} [Fibration p][KanComplex Y] (h : IsWeakEquiv p) :
    MonoRLP p := by
 let : KanComplex X := isFibrant_of_fibration p
 exact KanHomotopy.monoRLP_of_bijective_postcompose p ((isHomotopyEquiv p h).bijective_postcompose
     _).2 ((isHomotopyEquiv p h).bijective_postcompose _).1

lemma weakEquiv_pullback_of_fibration {p : X⟶Y} [Fibration p] {i : A⟶Y} {l : Z⟶X} {r : Z⟶A}
    (u : IsPullback l r p i) (h : IsWeakEquiv p) :
    IsWeakEquiv r := by
 let S := isPullback_map u
 refine IsWeakEquiv.iff_kanReplacement_homotopyEquiv.mpr (homotopyEquiv_of_monoRLP
     (((MorphismProperty.monomorphisms _).rlp).of_isPullback S (?_ : MonoRLP (map p))))
 exact monoRLP_of_kan_target (IsWeakEquiv.iff_kanReplacement.mp h)

lemma fibration_pullback (p : X⟶Y) [Fibration p] (i : A⟶Y) : Fibration (pullback.snd p i) :=
 (SSet.modelCategoryQuillen.fibration_iff _).mpr (J.rlp.pullback_snd p i
     ((SSet.modelCategoryQuillen.fibration_iff p).mp inferInstance))
local notation "Poi" => (Δ[0] : SSet)
private instance : KanComplex (Δ[0] : SSet.{u}) := by
 change Fibration (terminal.from Poi)
 let v : (Δ[0] : SSet.{u})≅ ⊤_ _ := stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
 rw [show terminal.from Poi = v.hom from Subsingleton.elim ..]; infer_instance

private lemma lift_from_zero (p : X⟶Y) [Fibration p] (q : A⊗ Interval⟶Y) (f : A⟶X)
    (w : f≫p = endpoint A 0 ≫q) :
    ∃ L : A⊗ Interval⟶X, L≫p = q ∧ endpoint _ 0≫L = f := by
 let a := A ◁ vertexZeroInclusion.{u}
 have t : CommSq (fst A (sourceVertex:SSet)≫ f) a p q:= by constructor; rw [show a=A ◁ vertexZeroInclusion from rfl,whisker_vertexZero]; simp [w,← KanHomotopy.endpoint_zero]
 have :=
   ((anodyneExtensions.horn_ι (i := (0 : Fin 2))).whiskerLeft A) p
     ((HomotopicalAlgebra.fibration_iff p).mp inferInstance)
 exact ⟨t.lift, t.fac_right, by rw[endpoint_factors, Category.assoc]; erw [t.fac_left]; simp⟩

private lemma lifting_boundary {p : X⟶Y}[Fibration p] (h : IsWeakEquiv p) (n : ℕ) :
    HasLiftingProperty (boundary n).ι p := by
 let A := (boundary.{u} n).toSSet
 let i : A⟶ Δ[n] := (boundary n).ι
 constructor; intro f g sq
 let F:Δ[n]⊗ Interval⟶ Y := (mappingSpace.simplexContraction ⦋n⦌).h ≫g
 let ξ := mappingSpace.lastVertexPoint.{u} ⦋n⦌
 let y := g.app _ ξ
 have h0: endpoint _ 0≫F=g:= by unfold F; rw[← KanHomotopy.endpoint_zero,← Category.assoc,(mappingSpace.simplexContraction ⦋n⦌).h₀];rfl
 have h1:endpoint _ 1≫F=SSet.const y:= by unfold F; rw[← KanHomotopy.endpoint_one,← Category.assoc,(mappingSpace.simplexContraction ⦋n⦌).h₁]; exact SSet.const_comp ..
 let q : Poi⟶Y := SSet.const y
 let P := _root_.CategoryTheory.Limits.pullback p q
 let π := pullback.snd p q
 let : Fibration π := fibration_pullback ..
 have w : MonoRLP π :=
   monoRLP_of_kan_target (weakEquiv_pullback_of_fibration (IsPullback.of_hasPullback p q) h)
 obtain ⟨L, a, l⟩ := lift_from_zero p (i ▷ Interval≫ F) f (sq.w.trans (by change i≫g = _; rw [← Category.assoc, ← endpoint_natural, Category.assoc, h0]))
 have e: (endpoint _ 1≫L) ≫ p = SSet.const y := by rw[Category.assoc,a,← Category.assoc,← endpoint_natural,Category.assoc,h1,SSet.comp_const]
 let f' : A⟶P := pullback.lift (endpoint A 1≫ L) (stdSimplex.isTerminalObj₀.from _) (by rw [e];exact rfl)
 let g' := stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})
 obtain ⟨K, k, z⟩ := exists_lift π w i (f := f') (g := g') ⟨stdSimplex.ext₀ ..⟩
 let p' := K≫pullback.fst p q
 have c : i≫ p' = endpoint _ 1≫ L := by unfold p'; rw[← Category.assoc,k,pullback.lift_fst]
 have d : p' ≫ p = endpoint _ 1≫ F:= by unfold p'; rw[Category.assoc,pullback.condition,h1];exact rfl
 obtain ⟨t, g, r⟩ := HornFace.lift_cylinder i (p := p) 1 L F a p' c d
 refine CommSq.HasLift.mk' ⟨endpoint _ 0≫ t, ?_, ?_⟩
 · exact (show i ≫ endpoint _ 0 ≫ t =
       f from by rw [← Category.assoc, endpoint_natural, Category.assoc, g, l])
 rw[Category.assoc, r, h0]

theorem monoRLP_of_weakEquiv {p : X⟶Y}[Fibration p] (h : IsWeakEquiv p) : MonoRLP p := by
 unfold MonoRLP; rw [rlp_monomorphisms]; rintro _ _ _ ⟨n⟩; exact lifting_boundary h n

theorem weakEquiv_of_monoRLP {p : X⟶Y} (h : MonoRLP p) : IsWeakEquiv p :=
  weakEquiv_of_homotopyEquiv (homotopyEquiv_of_monoRLP h)

end KanModel

end

end OAI.AlgebraicTopology.SimplicialSet.KanTest

namespace OAI.AlgebraicTopology.SimplicialSet.KanTest.KanModel

open _root_.CategoryTheory Limits SSet HomotopicalAlgebra MonoidalCategory MonoidalClosed
  SimplicialObject Function
open SSet.modelCategoryQuillen
open scoped Simplicial

noncomputable section
universe u
variable {X Y Z : SSet.{u}}
open IsWeakEquiv Classical Lifting

scoped instance weakEquivalences : CategoryWithWeakEquivalences SSet := ⟨fun _ _ f => IsWeakEquiv f⟩
private abbrev monos : MorphismProperty SSet.{u} := MorphismProperty.monomorphisms _

private instance twoOutOfThree :
    (_root_.HomotopicalAlgebra.weakEquivalences SSet.{u}).HasTwoOutOfThreeProperty where
  comp_mem _ _ := IsWeakEquiv.comp
  of_postcomp _ _ := IsWeakEquiv.of_after
  of_precomp _ _ := IsWeakEquiv.of_before

open MorphismProperty

private instance weakFactorizationSystem (T : MorphismProperty SSet.{u})
    [h : HasSmallObjectArgument.{u} T] :
    IsWeakFactorizationSystem T.rlp.llp T.rlp where
 rlp := MorphismProperty.rlp_llp_rlp T
 llp := rfl

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType
local instance : IsSmall.{u} I.{u}:= isSmall_ofHoms ..
local instance : IsCardinalForSmallObjectArgument I.{u} Cardinal.aleph0.{u} where
 preservesColimit {A B X Y} i w f h := by
   have : IsFinitelyPresentable.{u} A := by cases w; infer_instance
   infer_instance
local instance : HasSmallObjectArgument.{u} I.{u}:= ⟨.aleph0,inferInstance,inferInstance,inferInstance⟩
private lemma llp_rlp_le_monos (T : MorphismProperty SSet.{u}) [HasSmallObjectArgument.{u} T]
    (h : T ≤ monos) :
    T.rlp.llp ≤ monos := by
 rw [llp_rlp_of_hasSmallObjectArgument.{u}]
 rw [retracts_le_iff, transfiniteCompositions_le_iff, pushouts_le_iff, coproducts_le_iff]; exact h

private theorem llp_rlp_boundaries : I.{u}.rlp.llp = monos :=
  le_antisymm (llp_rlp_le_monos _ I_le_monomorphisms)
    (by rw [←rlp_monomorphisms]; exact monos.le_llp_rlp)

private theorem trivialFibrations_eq : (trivialFibrations SSet.{u}) = I.{u}.rlp := by
 rw[←rlp_monomorphisms]; ext X Y p
 exact ⟨fun h => by obtain ⟨s, k⟩ := (mem_trivialFibrations_iff _).mp h; let := s; apply monoRLP_of_weakEquiv; exact (_root_.HomotopicalAlgebra.weakEquivalence_iff p).mp k, fun h => ⟨show J.rlp p from antitone_rlp J_le_monomorphisms _ h, weakEquiv_of_monoRLP h⟩⟩

private theorem trivialCofibrations_eq : (trivialCofibrations SSet.{u}) = J.{u}.rlp.llp := by
 have m : J.{u}.rlp.llp ≤ monos := llp_rlp_le_monos _ J_le_monomorphisms
 have w {A B : SSet.{u}} (i : A⟶B)(h : J.rlp.llp i) : IsWeakEquiv i := weakEquiv_of_kanLLP (by
    intro C D p hp
    rcases hp with ⟨n, A, s⟩
    exact h _ ((modelCategoryQuillen.fibration_iff _).mp (by exact inferInstance)))
 ext A B i
 refine ⟨fun a => ?_, fun b => ⟨m i b, w i b⟩⟩
 let F := factorizationData J.rlp.llp J.rlp i
 have b : IsWeakEquiv F.p := IsWeakEquiv.of_before (w _ F.hi) (by rw [F.fac]; exact a.2)
 let s : Fibration F.p := (modelCategoryQuillen.fibration_iff _).mpr F.hp
 have ℓ : Mono i := a.1; have := monoRLP_of_weakEquiv b i (show Mono i from ℓ)
 exact of_retract (RetractArrow.ofLeftLiftingProperty F.fac) F.hi
local instance : IsWeakFactorizationSystem (trivialCofibrations SSet.{u}) (fibrations SSet) := by rw[trivialCofibrations_eq,fibrations_eq];infer_instance
local instance : IsWeakFactorizationSystem (cofibrations SSet.{u}) (trivialFibrations SSet) := by rw[trivialFibrations_eq]; change IsWeakFactorizationSystem monos _;rw[← llp_rlp_boundaries];infer_instance

@[instance_reducible]
scoped instance modelCategory : ModelCategory SSet.{u}:= ModelCategory.mk' _
@[simp] lemma weakEquivalence_iff {p : X⟶Y} : WeakEquivalence p ↔ IsWeakEquiv p :=
  _root_.HomotopicalAlgebra.weakEquivalence_iff p

end

end OAI.AlgebraicTopology.SimplicialSet.KanTest.KanModel
