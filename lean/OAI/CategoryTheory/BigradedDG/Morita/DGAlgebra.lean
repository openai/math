import Mathlib.CategoryTheory.Monoidal.Internal.Limits
import OAI.CategoryTheory.DG.DGCat.Limits

/-!
One-object differential graded categories give bigraded algebras and monoid objects in complexes.
-/

/-! The symmetric monoidal category of DG algebras. -/

namespace OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG DGCat DG

instance : Category DGAlgebra where
  Hom A B := DGCat.DGFunctor A.toCategory B.toCategory
  id _ := DGFunctor.id _
  comp f g := g.comp f
  id_comp f := f.comp_id
  comp_id f := f.id_comp
  assoc _ _ _ := (DGFunctor.comp_assoc ..).symm

def asCategory : DGAlgebra ⥤ DG.DGCat where
  obj A := A.toCategory
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : asCategory.Faithful where
  map_injective e := e

instance : asCategory.Full where
  map_surjective f := ⟨f, rfl⟩

abbrev complex (A : DGAlgebra) := A.homComplex () ()

def asChain : DGAlgebra ⥤ Cochain where
  obj := complex
  map f := DGFunctor.map f () ()
  map_id _ := rfl
  map_comp _ _ := rfl

instance : asChain.Faithful where
  map_injective e :=
    DGFunctor.ext' (funext (fun _ => rfl)) (fun _ _ => heq_of_eq e)

variable {A B C D : DGAlgebra}

abbrev chainMap (f : A ⟶ B) : Hom A.complex B.complex :=
  DGFunctor.map f () ()

lemma hom_ext {f g : A ⟶ B}
    (h : ∀ x, chainMap f x = chainMap g x) : f = g :=
  asChain.map_injective (CochainMap.eq_of_apply_eq h)

abbrev atObj {X Y : DG.DGCat} (f : X ⟶ Y) (x : X.Obj) :
    ((IndexedCategory.ofCategory X).endAlgebra x) ⟶ ((IndexedCategory.ofCategory Y).endAlgebra
        (DGFunctor.obj f x)) :=
  ⟨id, fun _ _ => DGFunctor.map f x x, fun _ _ => DGFunctor.map_comp f _ _,
      fun _ => DGFunctor.map_unit f x⟩

/-- Package two morphisms into an iso with a given iso on underlying chains. -/
def iso (f : A ⟶ B) (g : B ⟶ A) (e : A.complex ≅ B.complex)
    (hf : chainMap f = e.hom := by rfl)
    (hg : chainMap g = e.inv := by rfl) : A ≅ B where
  hom := f
  inv := g
  hom_inv_id := asChain.map_injective (by
    change (show A.complex ⟶ B.complex from chainMap f) ≫ chainMap g = 𝟙 _
    rw [hf, hg, e.hom_inv_id])
  inv_hom_id := asChain.map_injective (by
    change (show B.complex ⟶ A.complex from chainMap g) ≫ chainMap f = 𝟙 _
    rw [hf, hg, e.inv_hom_id])

abbrev tensorHom (f : A ⟶ B) (g : C ⟶ D) : A ▪ C ⟶ B ▪ D :=
  atObj (asCategory.map f ⊗ₘ asCategory.map g) ((), ())

instance : MonoidalCategory DGAlgebra where
  tensorObj := DGAlgebra.tensor
  whiskerLeft A _ _ f := tensorHom (𝟙 A) f
  whiskerRight f C := tensorHom f (𝟙 C)
  tensorHom f g := tensorHom f g
  tensorUnit := scalarAlgebra
  associator A B C := iso
    (atObj (α_ A.toCategory B.toCategory C.toCategory).hom (((), ()), ()))
    (atObj (α_ A.toCategory B.toCategory C.toCategory).inv ((), ((), ())))
    (α_ A.complex B.complex C.complex)
  leftUnitor A := iso
    (atObj (λ_ A.toCategory).hom ((), ()))
    (atObj (λ_ A.toCategory).inv ())
    (λ_ A.complex)
  rightUnitor A := iso
    (atObj (ρ_ A.toCategory).hom ((), ()))
    (atObj (ρ_ A.toCategory).inv ())
    (ρ_ A.complex)
  tensorHom_def f g := asChain.map_injective
    (tensorHom_def (asChain.map f) (asChain.map g))
  id_tensorHom_id A B := asChain.map_injective
    (id_tensorHom_id A.complex B.complex)
  tensorHom_comp_tensorHom f f' g g' := asChain.map_injective
    (tensorHom_comp_tensorHom (asChain.map f) (asChain.map f')
      (asChain.map g) (asChain.map g'))
  whiskerLeft_id A B := asChain.map_injective
    (whiskerLeft_id A.complex B.complex)
  id_whiskerRight A B := asChain.map_injective
    (id_whiskerRight A.complex B.complex)

  associator_naturality f g h := asChain.map_injective
    (associator_naturality (asChain.map f) (asChain.map g) (asChain.map h))
  leftUnitor_naturality f := asChain.map_injective
    (leftUnitor_naturality (asChain.map f))
  rightUnitor_naturality f := asChain.map_injective
    (rightUnitor_naturality (asChain.map f))
  pentagon A B C D := asChain.map_injective
    (pentagon A.complex B.complex C.complex D.complex)
  triangle A B := asChain.map_injective
    (triangle A.complex B.complex)

instance : SymmetricCategory DGAlgebra where
  braiding A B := iso
    (atObj (β_ A.toCategory B.toCategory).hom ((), ()))
    (atObj (β_ A.toCategory B.toCategory).inv ((), ()))
    (β_ A.complex B.complex)
  braiding_naturality_left f Z := asChain.map_injective
    (BraidedCategory.braiding_naturality_left (asChain.map f) Z.complex)
  braiding_naturality_right X _ _ f := asChain.map_injective
    (BraidedCategory.braiding_naturality_right X.complex (asChain.map f))
  hexagon_forward X Y Z := asChain.map_injective
    (BraidedCategory.hexagon_forward X.complex Y.complex Z.complex)
  hexagon_reverse X Y Z := asChain.map_injective
    (BraidedCategory.hexagon_reverse X.complex Y.complex Z.complex)
  symmetry X Y := asChain.map_injective
    (SymmetricCategory.symmetry X.complex Y.complex)

def asChainMonoidal : asChain.CoreMonoidal where
  εIso := .refl _
  μIso _ _ := .refl _
  μIso_hom_natural_left _ _ := CochainMap.eq_of_apply_eq (fun _ => rfl)
  μIso_hom_natural_right _ _ := CochainMap.eq_of_apply_eq (fun _ => rfl)
  associativity A B C :=
    Functor.LaxMonoidal.associativity (𝟭 Cochain) A.complex B.complex C.complex
  left_unitality A :=
    Functor.LaxMonoidal.left_unitality (𝟭 Cochain) A.complex
  right_unitality A :=
    Functor.LaxMonoidal.right_unitality (𝟭 Cochain) A.complex

instance : asChain.Monoidal := asChainMonoidal.toMonoidal

instance : asChain.Braided where
  braided _ _ := CochainMap.eq_of_apply_eq (fun _ => rfl)

end

end OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra

/-! Embedding of dg algebras in dg categories is strong symmetric monoidal. -/

namespace OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra

noncomputable section

open DG _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

/-- The structural iso just collapses the unique pair on objects. -/
def binary (A B : DGAlgebra) :
    asCategory.obj A ⊗ asCategory.obj B ≅ asCategory.obj (A ⊗ B) where
  hom := ⟨fun _ => (), fun _ _ => Cochain.id _, fun _ _ => rfl, fun _ => rfl⟩
  inv := ⟨fun _ => ((), ()), fun _ _ => Cochain.id _, fun _ _ => rfl, fun _ => rfl⟩

def asCategoryMonoidal : asCategory.CoreMonoidal where
  εIso := Iso.refl _
  μIso := binary
  μIso_hom_natural_left _ _ := rfl
  μIso_hom_natural_right _ _ := rfl
  associativity A B C := by
    refine DGFunctor.ext' rfl fun _ _ => ?_
    exact heq_of_eq (asChainMonoidal.associativity A B C)
  left_unitality A :=
    DGFunctor.ext' rfl fun _ _ => heq_of_eq (asChainMonoidal.left_unitality A)
  right_unitality A :=
    DGFunctor.ext' rfl fun _ _ => heq_of_eq (asChainMonoidal.right_unitality A)

instance : asCategory.Monoidal := asCategoryMonoidal.toMonoidal

instance : asCategory.Braided where
  braided _ _ := rfl

end

end OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra

/-! ## DG algebras as internal monoids in `Cochain` -/

namespace OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG DGCat DG

namespace MonoidObject

variable {W X Y Z : Cochain}

abbrev chainMap (f : X ⟶ Y) : Hom X Y := f

lemma map_ext {f g : X ⟶ Y} (h : ∀ x, MonoidObject.chainMap f x = MonoidObject.chainMap g x) :
    f = g :=
  CochainMap.eq_of_apply_eq h

lemma congr_chainMap {f g : X ⟶ Y} (h : f = g) (x) :
    MonoidObject.chainMap f x = MonoidObject.chainMap g x := by
  rw [h]

abbrev pureTensor (X Y : Cochain) (x : X) (y : Y) : (X ⊗ Y).V := (product X Y).e x y

lemma tensor_ext {f g : X ⊗ Y ⟶ Z} (h : ∀ x y, MonoidObject.chainMap f (pureTensor X Y x y) =
      MonoidObject.chainMap g (pureTensor X Y x y)) :
    f = g := by
  apply map_ext
  refine Tensor.induction X Y (fun z => MonoidObject.chainMap f z = MonoidObject.chainMap g z) ?_ h
    ?_
  · rw [CochainMap.map_zero, CochainMap.map_zero]
  intro x y hx hy
  rw [CochainMap.map_add, CochainMap.map_add, hx, hy]

lemma three_ext {f g : (W ⊗ X) ⊗ Y ⟶ Z}
    (h : ∀ w x y, MonoidObject.chainMap f (pureTensor _ Y (pureTensor W X w x) y) =
        MonoidObject.chainMap g (pureTensor _ Y (pureTensor W X w x) y)) :
    f = g := by
  apply tensor_ext
  intro t y
  refine Tensor.induction W X (fun z => MonoidObject.chainMap f (pureTensor _ Y z y) =
      MonoidObject.chainMap g (pureTensor _ Y z y))
    ?_ (fun w x => h w x y) ?_ t
  · rw [pureTensor, map_zero, LinearMap.zero_apply, CochainMap.map_zero, CochainMap.map_zero]
  intro x t hx ht
  rw [pureTensor, map_add, LinearMap.add_apply, CochainMap.map_add, CochainMap.map_add]
  exact congrArg₂ _ hx ht

lemma chainMap_tensor (f : W ⟶ X) (g : Y ⟶ Z) (x y) :
    MonoidObject.chainMap (f ⊗ₘ g) (pureTensor W Y x y) = pureTensor X Z (MonoidObject.chainMap f x)
      (MonoidObject.chainMap g y) :=
  Tensor.map_prod _ _ _ _

lemma chainMap_left (f : Y ⟶ Z) (x y) :
    MonoidObject.chainMap (X ◁ f) (pureTensor X Y x y) = pureTensor X Z x
      (MonoidObject.chainMap f y) :=
  Tensor.map_prod X.id _ _ _

lemma chainMap_right (f : X ⟶ Y) (x z) :
    MonoidObject.chainMap (f ▷ Z) (pureTensor X Z x z) = pureTensor Y Z
      (MonoidObject.chainMap f x) z :=
  Tensor.map_prod _ Z.id _ _

lemma chainMap_assoc (x y z) :
    MonoidObject.chainMap (α_ X Y Z).hom (pureTensor _ _ (pureTensor _ _ x y) z) =
      pureTensor _ _ x (pureTensor _ _ y z) :=
  Tensor.assocIso_prod ..

lemma chainMap_linv (x) :
    MonoidObject.chainMap (λ_ X).inv x = pureTensor _ X (1 : ℂ) x := rfl

lemma chainMap_rinv (x) :
    MonoidObject.chainMap (ρ_ X).inv x = pureTensor X _ x (1 : ℂ) :=
  TensorUnit.rightUnitor_inv _ _

lemma chainMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    MonoidObject.chainMap (f ≫ g) x = MonoidObject.chainMap g (MonoidObject.chainMap f x) := rfl

lemma chainMap_id (x) : MonoidObject.chainMap (𝟙 X) x = x := rfl

lemma unit_ext {f g : 𝟙_ Cochain ⟶ X} (h : MonoidObject.chainMap f (1 : ℂ) =
      MonoidObject.chainMap g (1 : ℂ)) :
    f = g := map_ext fun c => by
  have e : c = (c : ℂ) • (1 : ℂ) := (@mul_one ℂ _ c).symm
  rw [e, CochainMap.map_smul, CochainMap.map_smul, h]

def productMap (A : DGAlgebra) : A.complex ⊗ A.complex ⟶ A.complex :=
  Tensor.lift (A.compPair () () ())

def unitMap (A : DGAlgebra) : 𝟙_ Cochain ⟶ A.complex :=
  DGFunctor.map (TensorUnit.point A.toCategory ()) () ()

lemma product_pureTensor (A : DGAlgebra) (x y) :
    MonoidObject.chainMap (productMap A) (pureTensor _ _ x y) = (A.compPair () () ()).e x y :=
  Tensor.lift_prod ..

lemma unit_one (A : DGAlgebra) :
    MonoidObject.chainMap (unitMap A) (1 : ℂ) = A.id () :=
  DGFunctor.map_unit (TensorUnit.point A.toCategory ()) ()

def ofAlg (A : DGAlgebra) : Mon Cochain where
  X := A.complex
  mon.one := unitMap A
  mon.mul := productMap A
  mon.one_mul := by
    rw [← cancel_epi (λ_ _).inv, CategoryTheory.Iso.inv_hom_id]
    apply map_ext
    intro x
    rw [chainMap_comp, chainMap_comp, chainMap_linv, chainMap_right, unit_one, product_pureTensor,
        chainMap_id]
    exact A.id_comp () () x
  mon.mul_one := by
    rw [← cancel_epi (ρ_ _).inv, CategoryTheory.Iso.inv_hom_id]
    apply map_ext
    intro x
    rw [chainMap_comp, chainMap_comp, chainMap_rinv, chainMap_left, unit_one, product_pureTensor,
        chainMap_id]
    exact A.comp_id () () x
  mon.mul_assoc := by
    apply three_ext
    intro x y z
    simp only [chainMap_comp, chainMap_right, chainMap_assoc, chainMap_left, product_pureTensor]
    exact (A.assoc x y z).symm

open scoped MonObj

def fromMon (A : Mon Cochain) : DGAlgebra where
  homComplex _ _ := A.X
  compPair _ _ _ := (product _ _).post (MonoidObject.chainMap μ[A.X])
  id _ := MonoidObject.chainMap η[A.X] (1 : ℂ)
  id_degree _ := (MonoidObject.chainMap η[A.X]).preservesDegree (TensorUnit.mem_degree_zero _)
  id_closed _ := ((MonoidObject.chainMap η[A.X]).comm _).symm.trans (MonoidObject.chainMap η[A.X]).map_zero
  assoc {i j k l} x y z := by
    have e := congr_chainMap (MonObj.mul_assoc A.X)
      (pureTensor _ _ (pureTensor _ _ x y) z)
    simp only [chainMap_comp, chainMap_right, chainMap_assoc, chainMap_left] at e
    exact e.symm
  comp_id _ _ x := by
    have e := congr_chainMap (show (ρ_ A.X).inv ≫ A.X ◁ η[A.X] ≫ μ[A.X] = 𝟙 _ by
      rw [MonObj.mul_one, CategoryTheory.Iso.inv_hom_id]) x
    rw [chainMap_comp, chainMap_rinv, chainMap_comp, chainMap_left, chainMap_id] at e
    exact e
  id_comp _ _ x := by
    have e := congr_chainMap (show (λ_ A.X).inv ≫ η[A.X] ▷ A.X ≫ μ[A.X] = 𝟙 _ by
      rw [MonObj.one_mul, CategoryTheory.Iso.inv_hom_id]) x
    rw [chainMap_comp, chainMap_linv, chainMap_comp, chainMap_right, chainMap_id] at e
    exact e

def toMonMap {A B : DGAlgebra} (f : A ⟶ B) :
    ofAlg A ⟶ ofAlg B :=
  Mon.Hom.mk' (asChain.map f) (by
    change unitMap A ≫ _ = unitMap B
    apply unit_ext
    rw [chainMap_comp, unit_one, unit_one]
    exact DGFunctor.map_unit f ()) (by
    let g : A.complex ⟶ B.complex := asChain.map f
    change productMap A ≫ g = (g ⊗ₘ g) ≫ productMap B
    apply tensor_ext
    intro x y
    rw [chainMap_comp, chainMap_comp, chainMap_tensor, product_pureTensor, product_pureTensor]
    exact DGFunctor.map_comp f x y)

def fromMonMap {A B : Mon Cochain} (f : A ⟶ B) :
    fromMon A ⟶ fromMon B where
  obj := id
  map _ _ := f.hom
  map_comp := by
    intro _ _ _ x y
    have e := congr_chainMap (IsMonHom.mul_hom f.hom) (pureTensor _ _ x y)
    rw [chainMap_comp, chainMap_comp, chainMap_tensor] at e
    exact e
  map_unit _ := congr_chainMap (IsMonHom.one_hom f.hom) (1 : ℂ)

end MonoidObject

open MonoidObject

def asMon : DGAlgebra ⥤ Mon Cochain where
  obj := ofAlg
  map := toMonMap
  map_id _ := rfl
  map_comp _ _ := rfl

def ofMon : Mon Cochain ⥤ DGAlgebra where
  obj := fromMon
  map := fromMonMap
  map_id _ := rfl
  map_comp _ _ := rfl

def monEquivalence : DGAlgebra ≌ Mon Cochain where
  functor := asMon
  inverse := ofMon
  unitIso := NatIso.ofComponents (fun A =>
    DGAlgebra.iso {
      obj := id
      map _ _ := 𝟙 A.complex
      map_comp := by
        intro _ _ _ x y
        exact (product_pureTensor A x y).symm
      map_unit _ := (unit_one A).symm
    } {
      obj := id
      map _ _ := 𝟙 A.complex
      map_comp := by
        intro _ _ _ x y
        exact product_pureTensor A x y
      map_unit _ := unit_one A
    } (CategoryTheory.Iso.refl _)) (fun f => asChain.map_injective <|
      map_ext fun _ => rfl)
  counitIso := NatIso.ofComponents (fun A => by
    let X := fromMon A
    have e : unitMap X = MonObj.one (X := A.X) :=
      unit_ext (unit_one X)
    have p : productMap X = MonObj.mul (X := A.X) :=
      tensor_ext (product_pureTensor X)
    exact {
      hom := Mon.Hom.mk' (𝟙 A.X)
        ((Category.comp_id _).trans e)
        (by
          change productMap X ≫ _ = _
          erw [Category.comp_id, id_tensorHom_id, Category.id_comp]
          exact p)
      inv := Mon.Hom.mk' (𝟙 A.X)
        ((Category.comp_id _).trans e.symm)
        (by
          erw [Category.comp_id, id_tensorHom_id, Category.id_comp]
          exact p.symm)
      hom_inv_id := Mon.Hom.ext' (Category.comp_id (𝟙 A.X))
      inv_hom_id := Mon.Hom.ext' (Category.comp_id (𝟙 A.X))
    }) (fun _ => Mon.Hom.ext' (map_ext fun _ => rfl))
  functor_unitIso_comp _ := Mon.Hom.ext' (map_ext fun _ => rfl)

instance : asMon.IsEquivalence := monEquivalence.isEquivalence_functor

instance : ofMon.IsEquivalence := monEquivalence.symm.isEquivalence_functor

lemma asMon_forget : asMon ⋙ Mon.forget Cochain = asChain := rfl

end

end OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra

namespace OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG DGCat DG

namespace MonoidObject

variable {W X Y Z : Cochain}

lemma chainMap_assoc_inv (x y z) :
    MonoidObject.chainMap (α_ X Y Z).inv (pureTensor _ _ x (pureTensor _ _ y z)) =
      pureTensor _ _ (pureTensor _ _ x y) z := by
  rw [← chainMap_assoc, ← chainMap_comp, CategoryTheory.Iso.hom_inv_id, chainMap_id]

lemma chainMap_swap {x : X} {y : Y} {i j}
    (hx : x ∈ X.G i) (hy : y ∈ Y.G j) :
    MonoidObject.chainMap (β_ X Y).hom (pureTensor _ _ x y) = koszulSign i j • pureTensor _ _ y x :=
  Tensor.symmH_eq _ _ hx hy

lemma pureTensor_smul_left (x y) (c : ℂ) :
    pureTensor X Y (c • x) y = c • pureTensor _ _ x y := by
  rw [pureTensor, map_smul, LinearMap.smul_apply]

lemma pureTensor_smul_right (x y) (c : ℂ) :
    pureTensor X Y x (c • y) = c • pureTensor _ _ x y := by rw [pureTensor,map_smul]

lemma chainMap_tensorμ (w : W) {x : X} {y : Y} {i j}
    (hx : x ∈ X.G i) (hy : y ∈ Y.G j) (z : Z) :
    MonoidObject.chainMap (tensorμ W X Y Z) (pureTensor _ _ (pureTensor _ _ w x)
        (pureTensor _ _ y z)) =
      koszulSign i j • pureTensor _ _ (pureTensor _ _ w y) (pureTensor _ _ x z) := by
  rw [tensorμ]
  simp only [chainMap_comp, chainMap_assoc, chainMap_assoc_inv, chainMap_left, chainMap_right,
      chainMap_swap hx hy,
    pureTensor_smul_left, pureTensor_smul_right, CochainMap.map_smul]

theorem unit_tensor (A B : DGAlgebra) :
    unitMap (A ⊗ B) =
      (λ_ _).inv ≫ (unitMap A ⊗ₘ unitMap B) := by
  apply unit_ext
  erw [unit_one, chainMap_comp, chainMap_linv, chainMap_tensor (unitMap A) (unitMap B), unit_one,
      unit_one]
  rfl

theorem product_tensor (A B : DGAlgebra) :
    productMap (A ⊗ B) =
      tensorμ A.complex B.complex A.complex B.complex ≫ (productMap A ⊗ₘ productMap B) := by
  apply tensor_ext
  intro u v
  induction u using Tensor.ind (X := A.complex) (Y := B.complex) with
  | ha x y hx hy =>
    rw [pureTensor, map_add, LinearMap.add_apply, CochainMap.map_add, CochainMap.map_add]
    exact congrArg₂ _ hx hy
  | hp w x a i hw hx =>
    induction v using Tensor.ind (X := A.complex) (Y := B.complex) with
    | ha x y hx hy =>
      rw [pureTensor, map_add, CochainMap.map_add, CochainMap.map_add]
      exact congrArg₂ _ hx hy
    | hp y z j b hy hz =>
      rw [product_pureTensor, chainMap_comp]
      erw [chainMap_tensorμ w hx hy z]
      erw [CochainMap.map_smul, chainMap_tensor (productMap A) (productMap B), product_pureTensor,
          product_pureTensor]
      exact DGCategory.comp_prod (A := A.toCategory) (B := B.toCategory) ((), ()) ((), ()) ((), ())
        hx hy w z

theorem unit_oneObj :
    unitMap (𝟙_ DGAlgebra) = 𝟙 (𝟙_ Cochain) :=
  unit_ext (unit_one _)

theorem product_oneObj :
    productMap (𝟙_ DGAlgebra) = (λ_ (𝟙_ Cochain)).hom := by
  have e := MonObj.one_mul (ofAlg (𝟙_ DGAlgebra)).X
  change whiskerRight (unitMap (𝟙_ DGAlgebra)) _ ≫ _ = _ at e
  erw [unit_oneObj, id_whiskerRight, Category.id_comp] at e
  exact e

end MonoidObject

open MonoidObject

def asMonCore : asMon.CoreMonoidal where
  εIso := Mon.mkIso (.refl (𝟙_ Cochain))
    ((Category.comp_id _).trans unit_oneObj.symm)
    (by
      simp only [CategoryTheory.Iso.refl_hom]
      erw [Category.comp_id, id_tensorHom_id, Category.id_comp]
      exact product_oneObj.symm)
  μIso A B := Mon.mkIso (.refl (A.complex ⊗ B.complex))
    ((Category.comp_id _).trans (unit_tensor A B).symm)
    (by
      simp only [CategoryTheory.Iso.refl_hom]
      erw [Category.comp_id, id_tensorHom_id, Category.id_comp]
      exact (product_tensor A B).symm)
  μIso_hom_natural_left _ _ := Mon.Hom.ext' (map_ext fun _ => rfl)
  μIso_hom_natural_right _ _ := Mon.Hom.ext' (map_ext fun _ => rfl)
  associativity A B C := Mon.Hom.ext'
    (Functor.LaxMonoidal.associativity (𝟭 Cochain) A.complex B.complex C.complex)
  left_unitality A := Mon.Hom.ext'
    (Functor.LaxMonoidal.left_unitality (𝟭 Cochain) A.complex)
  right_unitality A := Mon.Hom.ext'
    (Functor.LaxMonoidal.right_unitality (𝟭 Cochain) A.complex)

instance : asMon.Monoidal := asMonCore.toMonoidal

instance : asMon.Braided where
  braided _ _ := Mon.Hom.ext' (map_ext fun _ => rfl)

namespace MonoidObject
open scoped MonObj

def overMonIso (A : DGAlgebra) (m : MonObj A.complex)
    (hu : unitMap A = m.one) (hp : productMap A = m.mul) :
    A ≅ ofMon.obj { X := A.complex, mon := m } :=
  monEquivalence.unitIso.app A ≪≫
  ofMon.mapIso (Mon.mkIso (M := asMon.obj A) (.refl A.complex)
    ((Category.comp_id _).trans hu)
    (by
      simp only [CategoryTheory.Iso.refl_hom]
      erw [Category.comp_id, id_tensorHom_id, Category.id_comp]
      exact hp))

theorem unit_mon (A : Mon Cochain) :
    unitMap (ofMon.obj A) = MonObj.one (X := A.X) :=
  unit_ext (unit_one _)

theorem product_mon (A : Mon Cochain) :
    productMap (ofMon.obj A) = MonObj.mul (X := A.X) :=
  tensor_ext (product_pureTensor _)

end MonoidObject

def ofMonCore : ofMon.CoreMonoidal where
  εIso := overMonIso (𝟙_ DGAlgebra) (𝟙_ (Mon Cochain)).mon unit_oneObj product_oneObj
  μIso A B := overMonIso (ofMon.obj A ⊗ ofMon.obj B) (A ⊗ B).mon
    (by rw [unit_tensor, unit_mon, unit_mon]; rfl)
    (by rw [product_tensor, product_mon, product_mon]; rfl)
  μIso_hom_natural_left _ _ := hom_ext fun _ => rfl
  μIso_hom_natural_right _ _ := hom_ext fun _ => rfl
  associativity A B C := asChain.map_injective
    (Functor.LaxMonoidal.associativity (𝟭 Cochain) A.X B.X C.X)
  left_unitality A := asChain.map_injective
    (Functor.LaxMonoidal.left_unitality (𝟭 Cochain) A.X)
  right_unitality A := asChain.map_injective
    (Functor.LaxMonoidal.right_unitality (𝟭 Cochain) A.X)

instance : ofMon.Monoidal := ofMonCore.toMonoidal

instance : ofMon.Braided where
  braided _ _ := hom_ext fun _ => rfl

end

end OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra

/-! Limits of DG algebras via equivalence to internal monoids. -/

namespace OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG

instance : HasLimits DGAlgebra := by
  have : HasLimits (Mon Cochain) := ⟨inferInstance⟩
  exact ⟨fun {_} _ => Adjunction.hasLimitsOfShape_of_equivalence asMon⟩

instance : PreservesLimits asChain := by
  rw [← asMon_forget]
  infer_instance

instance : asChain.ReflectsIsomorphisms := by
  rw [← asMon_forget]
  infer_instance

instance : ReflectsLimits asChain :=
  ⟨fun {_} _ => by exact reflectsLimitsOfShape_of_reflectsIsomorphisms⟩

instance (A : DGAlgebra) : PreservesFiniteLimits (tensorLeft A) := by
  have : PreservesFiniteLimits (tensorLeft A ⋙ asChain) :=
    inferInstanceAs (PreservesFiniteLimits (asChain ⋙ tensorLeft A.complex))
  exact preservesFiniteLimits_of_reflects_of_preserves _ asChain

instance (A : DGAlgebra) : PreservesFiniteLimits (tensorRight A) := by
  have : PreservesFiniteLimits (tensorRight A ⋙ asChain) :=
    inferInstanceAs (PreservesFiniteLimits (asChain ⋙ tensorRight A.complex))
  exact preservesFiniteLimits_of_reflects_of_preserves _ asChain

end

end OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra
