module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.CompactTransfer
public import OAI.NumberTheory.BirchSwinnertonDyer.MapExact

/-!
Compatibilities for `transfer`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.OAI.NumberTheory.BirchSwinnertonDyer


open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  (W : C ⥤ D) [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]

section
variable {X X₀ X' X'₀ : CochainComplex C ℤ} {Y Y' : CochainComplex D ℤ}
  (e : (W.mapHomologicalComplex _).obj X ⟶ Y)
  (r : X ⟶ X₀) [QuasiIso r]

/-- Compatibility with a degree-changing operation (e.g. a connecting map).
The operation is assumed to already be available on all four models, compatibly. -/
@[reassoc]
lemma transfer_op
    (e' : (W.mapHomologicalComplex _).obj X' ⟶ Y')
    (r' : X' ⟶ X'₀) [QuasiIso r']
    (i j : ℤ)
    (x : X.homology i ⟶ X'.homology j)
    (x₀ : X₀.homology i ⟶ X'₀.homology j)
    (w : ((W.mapHomologicalComplex _).obj X).homology i ⟶
      ((W.mapHomologicalComplex _).obj X').homology j)
    (y : Y.homology i ⟶ Y'.homology j)
    (he : w ≫ homologyMap e' j = homologyMap e i ≫ y)
    (hw : W.map x ≫ (X'.mapHomologyIso W j).inv = (X.mapHomologyIso W i).inv ≫ w)
    (hr : x ≫ homologyMap r' j = homologyMap r i ≫ x₀) :
    W.map x₀ ≫ transfer W e' r' j = transfer W e r i ≫ y := by
  rw [← cancel_epi (W.map (homologyMap r i)), transfer_fac_assoc, ← Category.assoc,
    ← W.map_comp, ← hr, W.map_comp, Category.assoc, transfer_fac, ← Category.assoc, hw,
    Category.assoc, he]

@[reassoc]
lemma transfer_naturality
    (e' : (W.mapHomologicalComplex _).obj X' ⟶ Y')
    (r' : X' ⟶ X'₀) [QuasiIso r']
    (x : X ⟶ X') (x₀ : X₀ ⟶ X'₀) (y : Y ⟶ Y')
    (he : (W.mapHomologicalComplex _).map x ≫ e' = e ≫ y)
    (hr : x ≫ r' = r ≫ x₀)
    (i : ℤ) :
    W.map (homologyMap x₀ i) ≫ transfer W e' r' i =
      transfer W e r i ≫ homologyMap y i :=
  transfer_op _ _ _ _ _ _ _ _ _ _ _
    (homologyMap_square he i) (mapHomologyIso_inv_naturality ..) (homologyMap_square hr i)

@[reassoc]
lemma transfer_natTrans
    (V : C ⥤ D) [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    (e' : (V.mapHomologicalComplex _).obj X ⟶ Y')
    (τ : W ⟶ V) (y : Y ⟶ Y')
    (he : (NatTrans.mapHomologicalComplex τ _).app X ≫ e' = e ≫ y)
    (i : ℤ) :
    τ.app _ ≫ transfer V e' r i = transfer W e r i ≫ homologyMap y i := by
  rw [← cancel_epi (W.map (homologyMap r i)), transfer_fac_assoc, τ.naturality_assoc,
    transfer_fac, X.mapHomologyIso_inv_naturality_natTrans_assoc, homologyMap_square he]

end

/-- Compatibility of transferred evaluation with connecting maps. -/
@[reassoc]
lemma transfer_δ'
    {X Y Z X₀ Y₀ Z₀ : CochainComplex C ℤ}
    {X' Y' Z' : CochainComplex D ℤ}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f₀ : X₀ ⟶ Y₀} {g₀ : Y₀ ⟶ Z₀}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (h : IsSES f g) (h₀ : IsSES f₀ g₀) (h' : IsSES f' g')
    (e₁ : (W.mapHomologicalComplex _).obj X ⟶ X')
    (e₂ : (W.mapHomologicalComplex _).obj Y ⟶ Y')
    (e₃ : (W.mapHomologicalComplex _).obj Z ⟶ Z')
    (r₁ : X ⟶ X₀) (r₂ : Y ⟶ Y₀) (r₃ : Z ⟶ Z₀) [QuasiIso r₁] [QuasiIso r₃]
    (ef : (W.mapHomologicalComplex _).map f ≫ e₂ = e₁ ≫ f')
    (eg : (W.mapHomologicalComplex _).map g ≫ e₃ = e₂ ≫ g')
    (rf : f ≫ r₂ = r₁ ≫ f₀) (rg : g ≫ r₃ = r₂ ≫ g₀)
    (i j : ℤ) (hij : i+1=j) :
    W.map (h₀.δ' i j hij) ≫ transfer W e₁ r₁ j =
      transfer W e₃ r₃ i ≫ h'.δ' i j hij :=
  transfer_op _ _ _ _ _ _ _ _ _ _ _
    ((h.mapComplex W).δ'_natural h' _ _ _ ef.symm eg.symm i j hij).symm
    (h.map_δ' W i j hij)
    (h.δ'_natural h₀ _ _ _ rf.symm rg.symm i j hij).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
