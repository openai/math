import OAI.CategoryTheory.DG.SimplicialTotal.Decalage

/-!
Totalization of simplicial DG algebras inherits a lax monoidal structure and preserves weak
equivalences.
-/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

open Functor.LaxMonoidal
open BigradedDG.Morita.DGAlgebra BigradedDG.Morita.DGAlgebra.MonoidObject

attribute [local irreducible] realize

variable {I : Type*} [Category* I]

/-- Underlying chains. -/
abbrev inChains (X : I ⥤ Morita.DGAlgebra) := X ⋙ asChain

namespace realizeAlg

def unitDiagram (X : I ⥤ Morita.DGAlgebra) : 𝟙_ (I ⥤ Cochain) ⟶ inChains X where
  app i := unitMap (X.obj i)
  naturality _ _ f :=
    (id_comp _).trans (IsMonHom.one_hom (asMon.map (X.map f)).hom).symm

def productDiagram (X : I ⥤ Morita.DGAlgebra) : inChains X ⊗ inChains X ⟶ inChains X where
  app i := productMap (X.obj i)
  naturality _ _ f := (IsMonHom.mul_hom (asMon.map (X.map f)).hom).symm

noncomputable def monDiagram (X : I ⥤ Morita.DGAlgebra) : Mon (I ⥤ Cochain) where
  X := inChains X
  mon.one := unitDiagram X
  mon.mul := productDiagram X
  mon.one_mul := NatTrans.ext (funext fun i => (asMon.obj (X.obj i)).mon.one_mul)
  mon.mul_one := NatTrans.ext (funext fun i => (asMon.obj (X.obj i)).mon.mul_one)
  mon.mul_assoc := NatTrans.ext (funext fun i => (asMon.obj (X.obj i)).mon.mul_assoc)

noncomputable def monDiagrams : (I ⥤ Morita.DGAlgebra) ⥤ Mon (I ⥤ Cochain) where
  obj := monDiagram
  map f := Mon.Hom.mk' (Functor.whiskerRight f asChain)
    (NatTrans.ext (funext fun i => IsMonHom.one_hom (asMon.map (f.app i)).hom))
    (NatTrans.ext (funext fun i => IsMonHom.mul_hom (asMon.map (f.app i)).hom))
  map_id _ := rfl
  map_comp _ _ := rfl

theorem productDiagram_tensor (X Y : I ⥤ Morita.DGAlgebra) :
    productDiagram (X ⊗ Y) =
      tensorμ (inChains X) (inChains Y) (inChains X) (inChains Y) ≫
      (productDiagram X ⊗ₘ productDiagram Y) :=
  NatTrans.ext (funext fun i => product_tensor (X.obj i) (Y.obj i))

theorem unitDiagram_tensor (X Y : I ⥤ Morita.DGAlgebra) :
    unitDiagram (X ⊗ Y) = (λ_ _).inv ≫ (unitDiagram X ⊗ₘ unitDiagram Y) :=
  NatTrans.ext (funext fun i => unit_tensor (X.obj i) (Y.obj i))

end realizeAlg

noncomputable def realizeAlg : (SimplexOp ⥤ Morita.DGAlgebra) ⥤ Morita.DGAlgebra :=
  realizeAlg.monDiagrams ⋙ realize.mapMon ⋙ ofMon

namespace realizeAlg

theorem unit_obj (X : SimplexOp ⥤ Morita.DGAlgebra) :
    unitMap (realizeAlg.obj X) = ε realize ≫ realize.map (unitDiagram X) :=
  unit_mon (realize.mapMon.obj (monDiagram X))

theorem product_obj (X : SimplexOp ⥤ Morita.DGAlgebra) :
    productMap (realizeAlg.obj X) =
      μ realize (inChains X) (inChains X) ≫ realize.map (productDiagram X) :=
  product_mon (realize.mapMon.obj (monDiagram X))

noncomputable def liftMap {A B : Morita.DGAlgebra} (f : A.complex ⟶ B.complex)
    (h₀ : unitMap A ≫ f = unitMap B)
    (h₂ : productMap A ≫ f = (f ⊗ₘ f) ≫ productMap B) :
    A ⟶ B :=
  monEquivalence.unitIso.hom.app A ≫
    ofMon.map (Mon.Hom.mk' (M := asMon.obj A) (N := asMon.obj B) f h₀ h₂) ≫
    monEquivalence.unitIso.inv.app B

noncomputable def laxUnit :
    𝟙_ Morita.DGAlgebra ⟶ realizeAlg.obj (𝟙_ (SimplexOp ⥤ Morita.DGAlgebra)) :=
  liftMap (ε realize) (by
    have e : unitDiagram (𝟙_ (SimplexOp ⥤ Morita.DGAlgebra)) = 𝟙 _ :=
      NatTrans.ext (funext fun _ => unit_oneObj)
    rw [unit_oneObj, unit_obj, e, realize.map_id]
    rfl) (by
    have e : productDiagram (𝟙_ (SimplexOp ⥤ Morita.DGAlgebra)) = (λ_ _).hom :=
      NatTrans.ext (funext fun _ => product_oneObj)
    rw [product_oneObj, product_obj, e]
    exact (leftUnitor_naturality (ε realize)).symm.trans
      (tensorUnit_whiskerLeft_comp_leftUnitor_hom realize (ε realize)))

noncomputable def laxMul (X Y : SimplexOp ⥤ Morita.DGAlgebra) :
    realizeAlg.obj X ⊗ realizeAlg.obj Y ⟶ realizeAlg.obj (X ⊗ Y) :=
  liftMap (μ realize (inChains X) (inChains Y)) (by

    rw [unit_tensor, unit_obj, unit_obj, unit_obj, unitDiagram_tensor]
    change ((λ_ _).inv ≫ ((ε realize ≫ _) ⊗ₘ (ε realize ≫ _))) ≫ _ =
      ε realize ≫ realize.map ((λ_ _).inv ≫ _)
    rw [← tensorHom_comp_tensorHom, assoc, assoc, μ_natural, ε_tensorHom_comp_μ_assoc,
      leftUnitor_naturality_assoc,CategoryTheory.Iso.inv_hom_id_assoc, realize.map_comp]) (by
    rw [product_tensor, product_obj, product_obj, product_obj, productDiagram_tensor]
    change (tensorμ (realize.obj (inChains X)) (realize.obj (inChains Y)) _ _ ≫
      ((μ realize _ _ ≫ _) ⊗ₘ (μ realize _ _ ≫ _))) ≫ μ realize (inChains X) (inChains Y) =
      (μ realize _ _ ⊗ₘ μ realize _ _) ≫ μ realize (inChains X ⊗ inChains Y) (inChains X ⊗ inChains Y) ≫
      realize.map (tensorμ (inChains X) (inChains Y) _ _ ≫ _)
    rw [← tensorHom_comp_tensorHom, assoc, assoc, μ_natural,
      tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc, realize.map_comp])

noncomputable instance : realizeAlg.LaxMonoidal where
  ε := laxUnit
  μ := laxMul
  μ_natural_left f Y := asChain.map_injective
    (μ_natural_left realize (Functor.whiskerRight f asChain) (inChains Y))
  μ_natural_right X f := asChain.map_injective
    (μ_natural_right realize (inChains X) (Functor.whiskerRight f asChain))
  left_unitality X := asChain.map_injective
    (left_unitality realize (inChains X))
  right_unitality X := asChain.map_injective
    (right_unitality realize (inChains X))
  associativity X Y Z := asChain.map_injective
    (associativity realize (inChains X) (inChains Y) (inChains Z))

noncomputable instance : realizeAlg.LaxBraided where
  braided X Y := asChain.map_injective
    (Functor.LaxBraided.braided (F := realize) (inChains X) (inChains Y))

lemma unit_of_iso_mul {A B : Morita.DGAlgebra} (f : A.complex ⟶ B.complex) (hf : IsIso f)
    (h₂ : productMap A ≫ f = (f ⊗ₘ f) ≫ productMap B) :
    unitMap A ≫ f = unitMap B := by
  apply MonoidObject.unit_ext
  rw [chainMap_comp, unit_one, unit_one]
  let x := MonoidObject.chainMap (inv f) (B.id ())
  have e : MonoidObject.chainMap f x = B.id () :=
    congr_chainMap (IsIso.inv_hom_id f) (B.id ())
  have t := congr_chainMap h₂ (pureTensor A.complex A.complex (A.id ()) x)
  rw [chainMap_comp, product_pureTensor, A.id_comp _ _ x, chainMap_comp, chainMap_tensor, e,
      product_pureTensor,
    B.comp_id _ _ _] at t
  exact t.symm

noncomputable def liftIso {A B : Morita.DGAlgebra} (f : A.complex ⟶ B.complex) (hf : IsIso f)
    (h₂ : productMap A ≫ f = (f ⊗ₘ f) ≫ productMap B) : A ⟶ B :=
  liftMap f (unit_of_iso_mul f hf h₂) h₂

end realizeAlg

theorem realizeAlg_asChain :
    realizeAlg ⋙ asChain = ((Functor.whiskeringRight SimplexOp Morita.DGAlgebra Cochain).obj
        asChain) ⋙ realize :=
  rfl

instance : PreservesFiniteLimits realizeAlg := by
  have : PreservesFiniteLimits (realizeAlg ⋙ asChain) := by
    rw [realizeAlg_asChain]
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves realizeAlg asChain

theorem homotopical_realizeAlg : Homotopical realizeAlg :=
  fun _ _ f h => homotopical_realize (f := Functor.whiskerRight f asChain) (fun i => h i)

instance : IsIso (ε realizeAlg) :=
  @isIso_of_reflects_iso _ _ _ _ _ _ _ asChain
    (inferInstanceAs (IsIso (ε realize))) _

instance (A : Morita.DGAlgebra) (X : SimplexOp ⥤ Morita.DGAlgebra) :
    IsIso (μ realizeAlg ((Functor.const SimplexOp).obj A) X) :=
  @isIso_of_reflects_iso _ _ _ _ _ _ _ asChain
    (inferInstanceAs (IsIso (μ realize (constDiagram.obj A.complex) (inChains X)))) _

instance (A : Morita.DGAlgebra) (X : SimplexOp ⥤ Morita.DGAlgebra) :
    IsIso (μ realizeAlg X ((Functor.const SimplexOp).obj A)) :=
  @isIso_of_reflects_iso _ _ _ _ _ _ _ asChain
    (inferInstanceAs (IsIso (μ realize (inChains X) (constDiagram.obj A.complex)))) _

theorem weakEq_μAlg (X Y : SimplexOp ⥤ Morita.DGAlgebra) : WeakEq (μ realizeAlg X Y) :=
  weakEq_μ (inChains X) (inChains Y)

end

/-! Total dg-algebra base and interchange. -/

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category

open Functor.LaxMonoidal
open BigradedDG.Morita.DGAlgebra BigradedDG.Morita.DGAlgebra.MonoidObject

attribute [local irreducible] realize

noncomputable def constantAugAlg : Functor.const SimplexOp ⋙ realizeAlg ⟶ 𝟭 Morita.DGAlgebra where
  app A := realizeAlg.liftIso (constAug.app A.complex) inferInstance (by
    have h : realizeAlg.productDiagram ((Functor.const SimplexOp).obj A) =
        μ constDiagram A.complex A.complex ≫ constDiagram.map (productMap A) := rfl
    change productMap (realizeAlg.obj ((Functor.const SimplexOp).obj A)) ≫ _ = _
    rw [realizeAlg.product_obj, h, realize.map_comp, ← assoc, assoc]
    change μ (constDiagram ⋙ realize) A.complex A.complex ≫ (constDiagram ⋙ realize).map
      (productMap A) ≫ constAug.app A.complex = _
    rw [constAug.naturality, ← assoc, NatTrans.IsMonoidal.tensor]
    rfl)
  naturality _ _ f := asChain.map_injective (constAug.naturality (asChain.map f))

instance : IsIso constantAugAlg :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun A =>
    @isIso_of_reflects_iso _ _ _ _ _ _ _ asChain (inferInstanceAs (IsIso (constAug.app A.complex)))
      _

instance : NatTrans.IsMonoidal constantAugAlg where
  unit := asChain.map_injective (NatTrans.IsMonoidal.unit (τ := constAug))
  tensor A B := asChain.map_injective (NatTrans.IsMonoidal.tensor (τ := constAug) A.complex B.complex)

namespace realizeAlg

noncomputable abbrev underlying₂ (X : SimplexOp ⥤ SimplexOp ⥤ Morita.DGAlgebra) :=
  X ⋙ (Functor.whiskeringRight SimplexOp Morita.DGAlgebra Cochain).obj asChain

noncomputable def productDiagram₂ (X : SimplexOp ⥤ SimplexOp ⥤ Morita.DGAlgebra) :
    underlying₂ X ⊗ underlying₂ X ⟶ underlying₂ X where
  app i := productDiagram (X.obj i)
  naturality _ _ f := NatTrans.ext (funext fun j =>
    (IsMonHom.mul_hom (asMon.map ((X.map f).app j)).hom).symm)

lemma product_iteratedRealization (X : SimplexOp ⥤ SimplexOp ⥤ Morita.DGAlgebra) :
    productMap ((iteratedRealization realizeAlg).obj X) =
      μ (iteratedRealization realize) (underlying₂ X) (underlying₂ X) ≫
        (iteratedRealization realize).map (productDiagram₂ X) := by
  have eq : productDiagram ((realizeRows realizeAlg).obj X) =
      μ (realizeRows realize) (underlying₂ X) (underlying₂ X) ≫ (realizeRows realize).map (productDiagram₂ X) :=
    NatTrans.ext (funext fun i => product_obj (X.obj i))
  refine (product_obj ((realizeRows realizeAlg).obj X)).trans ?_
  rw [eq, realize.map_comp, ← assoc]
  rfl

noncomputable def switch :
    iteratedRealization realizeAlg ⟶ flipFunctor SimplexOp SimplexOp Morita.DGAlgebra ⋙
      iteratedRealization realizeAlg where
  app X := liftIso (interchange.switch.app (underlying₂ X)) inferInstance (by
    change _ = _ ≫ productMap ((iteratedRealization realizeAlg).obj X.flip)
    rw [product_iteratedRealization, product_iteratedRealization, assoc,
        interchange.switch.naturality,
      ← assoc, multiplicative, assoc]
    rfl)
  naturality _ _ f := asChain.map_injective (interchange.switch.naturality
    (Functor.whiskerRight f ((Functor.whiskeringRight SimplexOp Morita.DGAlgebra Cochain).obj asChain)))

end realizeAlg

noncomputable def interchangeAlg : Interchange realizeAlg where
  base := constantAugAlg
  base_iso := inferInstance
  switch := realizeAlg.switch
  double X := asChain.map_injective (interchange.double (realizeAlg.underlying₂ X))
  edge X := asChain.map_injective (interchange.edge (inChains X))

lemma weakEq_realizeAlg_of_deformationRetract {X Y : SimplexOp ⥤ Morita.DGAlgebra} {f : X ⟶ Y}
    (h : DeformationRetract f) :
    WeakEq (realizeAlg.map f) :=
  deformationRetract_weakEq (h.map asChain)

theorem homotopyInvariantAlg : interchangeAlg.HomotopyInvariant where
  homotopical := homotopical_realizeAlg
  deformationRetract := weakEq_realizeAlg_of_deformationRetract

end

end OAI.CategoryTheory.DG.SimplicialTotal
