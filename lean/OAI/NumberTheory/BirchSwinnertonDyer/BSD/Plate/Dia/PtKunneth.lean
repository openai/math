module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Kunneth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvalKunneth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Kunneth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite

/-!
# Betti Künneth for diagrams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

namespace Dia

open Sing

theorem cup_kunneth (D E : Dia TopCat.{0}) (K : Type) [Field K]
    (h : D.FiniteType ∨ E.FiniteType) :
    ((tCup K).eval D E).Kunneth K := by
  apply (tCup_bilinear K).eval_kunneth
  intro i j
  rcases h with h | h
  · exact (h i).kunneth_left (E.X j) K
  · exact (h j).kunneth (D.X i) K

variable {C : Type u} [Category.{v} C] [ProdCat C]

theorem cupAlong_kunneth (D E : Dia C) (F : C ⥤ TopCat.{0}) (K : Type) [Field K]
    (hF : ProdCat.Preserves F) (h : (D.map F).FiniteType ∨ (E.map F).FiniteType) :
    (((tCup K).pre F).eval D E).Kunneth K :=
  ((tCup_bilinear K).eval_pre_kunneth_iff F hF D E).mpr (cup_kunneth _ _ _ h)

variable {R : Type} [CommRing R]

theorem finiteType_pt (D : Dia (QP R)) (b : R →+* ℂ) : (D.pt b).FiniteType :=
  fun i => (D.X i).finiteType_pt b

theorem ptCup_kunneth (D E : Dia (QP R)) (b : R →+* ℂ) (K : Type) [Field K] :
    (((tCup K).pre (QP.ptFunctor b)).eval D E).Kunneth K :=
  D.cupAlong_kunneth E _ K (QP.preserves_ptFunctor b) (.inl (D.finiteType_pt b))

theorem ptCup_bijective (D E : Dia (QP R)) (b : R →+* ℂ) (K : Type) [Field K] :
    Function.Bijective ((D.ptCup E b K).liftTensor (D.ptCup_bilinear E b K).balanced) :=
  (D.ptCup_kunneth E b K).bijective

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
