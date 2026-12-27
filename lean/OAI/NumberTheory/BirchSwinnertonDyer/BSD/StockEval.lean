module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Stock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Raw

/-!
# Stock evaluation compares with lattice realization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD

open SharedCat Log

attribute [local instance] Abelian.hasFiniteBiproducts

namespace Log.Raw

variable {R : Type*} [Ring R] {C : Type*} [Category* C] [Preadditive C]
  [HasFiniteBiproducts C] [IsIdempotentComplete C]
  (X : RObj R C) (F : Raw R ⥤ C) [F.Additive]
  (a : F.obj (unit R) ≅ X.X)
  (h : ∀ r, a.inv ≫ F.map (scalar R r) ≫ a.hom = X.act r)

include h

omit [F.Additive] in
lemma eval_square (r : R) :
    (toMatP R ⋙ X.evalP).map (scalar R r) ≫ X.evalPUnit.hom ≫ a.inv =
      (X.evalPUnit.hom ≫ a.inv) ≫ F.map (scalar R r) := by
  change X.evalP.map (MatP.scalar r) ≫ X.evalPUnit.hom ≫ a.inv =
    (X.evalPUnit.hom ≫ a.inv) ≫ F.map (scalar R r)
  erw [← cancel_epi X.evalPUnit.inv, ← cancel_mono a.hom]
  simp [h, RObj.evalP_scalar]

def evalIso : toMatP R ⋙ X.evalP ≅ F :=
  extendIso (X.evalPUnit ≪≫ a.symm) (eval_square X F a h)

lemma evalIso_unit :
    (evalIso X F a h).hom.app (unit R) = X.evalPUnit.hom ≫ a.inv :=
  extend_app_unit _ (eval_square X F a h)

end Log.Raw

namespace P3.Vol.Lat

variable {P : Probe} [P.Saturated] {R : Type*} [Ring R]
    (X : RObj R (Lat P))
    {C : Type*} [Category* C] [Preadditive C]
    (F : Lat P ⥤ C) [F.Additive]

def rawEvalUnit : (evalRaw X.ρ).obj (Raw.unit R) ≅ X.X :=
  (rawFrame X.ρ _).unitIso

lemma rawEvalUnit_scalar (r : R) :
    (rawEvalUnit X).inv ≫ (evalRaw X.ρ).map (Raw.scalar R r) ≫
        (rawEvalUnit X).hom = X.act r :=
  evalIncl_map_proj X.ρ (X := Raw.unit R) (Y := Raw.unit R) (Raw.scalar R r) () ()

lemma rawEvalUnit_post (r : R) :
    F.map (rawEvalUnit X).inv ≫ (evalRaw X.ρ ⋙ F).map (Raw.scalar R r) ≫
        F.map (rawEvalUnit X).hom = ((RObj.map F).obj X).act r := by
  erw [Functor.comp_map, ← F.map_comp, ← F.map_comp, rawEvalUnit_scalar]
  rfl

variable [HasFiniteBiproducts C] [IsIdempotentComplete C]

def rawEvalIso :
    Raw.toMatP R ⋙ ((RObj.map F).obj X).evalP ≅ evalRaw X.ρ ⋙ F :=
  Raw.evalIso _ _ (F.mapIso (rawEvalUnit X)) (rawEvalUnit_post X F)

lemma rawEvalIso_unit :
    (rawEvalIso X F).hom.app (Raw.unit R) =
      ((RObj.map F).obj X).evalPUnit.hom ≫ F.map (rawEvalUnit X).inv :=
  Raw.evalIso_unit ((RObj.map F).obj X) (evalRaw X.ρ ⋙ F)
    (F.mapIso (rawEvalUnit X)) (rawEvalUnit_post X F)

end P3.Vol.Lat

namespace P2.Realization

open P3.Vol

variable (R : Realization)

def stockEval :
    Raw.toMatP R.AQ ⋙ R.stock.evalP ≅ Lat.evalRaw R.W.actAQ ⋙ Lat.toQFunctor _ :=
  Lat.rawEvalIso R.stockLat _

end P2.Realization
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
