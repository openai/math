module
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Classes
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.OverH

/-!
# Fiber LES over an exact functor

Compatibility with all three maps, using `CochainComplex.overH`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CochainComplex

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D)
  {X Y : CochainComplex C ℤ} (φ : X ⟶ Y)
  {X' Y' : CochainComplex D ℤ} (ψ : X' ⟶ Y')

section
variable [F.Additive]
  (a : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X ⟶ X')
  (b : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y ⟶ Y')
  (h : a ≫ ψ = (F.mapHomologicalComplex _).map φ ≫ b)

instance [QuasiIso a] [QuasiIso b] : QuasiIso (mapOver F φ ψ a b h) := by
  unfold mapOver
  infer_instance

@[reassoc]
lemma inr_mapOver_f (i j : ℤ) (hj : j + 1 = i) :
    F.map (inr φ i j hj) ≫ (mapOver F φ ψ a b h).f i =
      b.f j ≫ inr ψ i j hj := by
  rw [mapOver, comp_f, inr_comm_f_assoc, inr_map_f]

end

variable [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

section
variable (a : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X ⟶ X')
  (b : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y ⟶ Y')
  (h : a ≫ ψ = (F.mapHomologicalComplex _).map φ ≫ b)

@[reassoc]
lemma overH_δ' (i j : ℤ) (hij : i + 1 = j) :
    F.map (δ' φ i j hij) ≫ overH F (mapOver F φ ψ a b h) j =
      overH F b i ≫ δ' ψ i j hij := by
  apply hom_ext_map_clsHom
  intro A y hy
  rw [← Category.assoc, ← F.map_comp, clsHom_δ', map_clsHom_overH,
    map_clsHom_overH_assoc, clsHom_δ']
  apply clsHom_congr
  rw [F.map_comp, Category.assoc, inr_mapOver_f, Category.assoc]

@[reassoc]
lemma overH_π (i : ℤ) :
    F.map (homologyMap (π φ) i) ≫ overH F a i =
      overH F (mapOver F φ ψ a b h) i ≫ homologyMap (π ψ) i :=
  overH_square F _ a (π φ) (π ψ) (mapOver_π F φ ψ a b h).symm _

-- For φ itself use `overH_square ... h.symm`.

end

@[reassoc]
lemma map_δ' (i j : ℤ) (hij : i + 1 = j) :
    F.map (δ' φ i j hij) ≫ ((mappingFiber φ).mapHomologyIso F j).inv ≫
      homologyMap (comm F φ) j =
      (Y.mapHomologyIso F i).inv ≫
        δ' ((F.mapHomologicalComplex _).map φ) i j hij := by
  simpa only [mapOver_id, homologyMap_id, Category.comp_id, overH] using
    overH_δ' F φ ((F.mapHomologicalComplex _).map φ) (𝟙 _) (𝟙 _) (by simp) i j hij

end OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber
