module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso

/-!
# Reading a comparison through an embedding
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex P3.Paired Functor
variable {C D E A : Type*} [Category* C] [Category* D] [Category* E] [Category* A]
  [Preadditive C] (K : D ⥤ E)

section
variable [Abelian D] [Abelian E]
  (H : C ⥤ D) [H.Additive] [K.Additive] [PreservesFiniteLimits K] [PreservesFiniteColimits K]

/-- Doing paired cohomology before/after postcomposing the realization. -/
def cohoThrough (n : ℤ) : coho H n ⋙ K ≅ coho (H ⋙ K) n :=
  let i : homologyFunctor D (.up ℤ) n ⋙ K ≅ K.mapHomologicalComplex _ ⋙ homologyFunctor E _ n :=
    NatIso.ofComponents (fun X => (X.mapHomologyIso K n).symm) (fun f => mapHomologyIso_inv_naturality K n f)
  let e : Pair.complexFunctor D ℤ ⋙ homologyFunctor D _ n ⋙ K ≅
      Pair.mapFunctor ℤ K ⋙ Pair.complexFunctor E ℤ ⋙ homologyFunctor E _ n :=
    isoWhiskerLeft _ i ≪≫ (Functor.associator ..).symm ≪≫
      isoWhiskerRight (Pair.complexCompare ℤ K) _ ≪≫ Functor.associator ..
  isoWhiskerLeft (Pair.mapFunctor ℤ H) e

end

variable [Linear ℂ C] {F G : A ⥤ C} {H : C ⥤ D} {J : C ⥤ E}

/-- Pull back a view along a fully faithful embedding, given a
natural identification. -/
def View.pull [K.Full] [K.Faithful] (e : H ⋙ K ≅ J) (v : View J F G) : View H F G where
  atObj X := K.preimageIso (e.app _ ≪≫ v.atObj X ≪≫ (e.app _).symm)
  natural z f := by
    apply K.map_injective
    simp only [K.map_comp,Functor.preimageIso_hom,K.map_preimage,
      Iso.trans_hom,Iso.symm_hom,Iso.app_hom,Iso.app_inv]
    change (H ⋙ K).map _ ≫ _ = _ ≫ (H ⋙ K).map _
    rw [e.hom.naturality_assoc, ← Category.assoc (J.map _), v.natural]
    simp only [Category.assoc,e.inv.naturality]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
