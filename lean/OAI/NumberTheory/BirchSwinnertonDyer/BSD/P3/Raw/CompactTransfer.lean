module

public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Passing evaluation to cohomology

Given a cochain map from W applied to one model of a complex, and a quasi-iso
to the desired model, induced map on cohomology, from W applied to cohomology
of the desired model. Here W is exact.

See TransferMore for compatibilities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  (W : C ⥤ D) [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
  {X X₀ : CochainComplex C ℤ} {Y : CochainComplex D ℤ}
  (e : (W.mapHomologicalComplex _).obj X ⟶ Y)
  (r : X ⟶ X₀) [QuasiIso r] (i : ℤ)

/-- Cofactor from wired cohomology of a desired model to cohomology of the wired model. -/
def sourceIso : W.obj (X₀.homology i) ≅
    ((W.mapHomologicalComplex _).obj X).homology i :=
  (asIso (W.map (homologyMap r i))).symm ≪≫ (X.mapHomologyIso W i).symm

def transfer : W.obj (X₀.homology i) ⟶ Y.homology i :=
  (sourceIso W r i).hom ≫ homologyMap e i

@[reassoc]
lemma transfer_fac :
    W.map (homologyMap r i) ≫ transfer W e r i =
      (X.mapHomologyIso W i).inv ≫ homologyMap e i := by
  simp [transfer, sourceIso]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
