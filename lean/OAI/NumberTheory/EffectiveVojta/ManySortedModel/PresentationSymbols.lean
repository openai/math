module

public import OAI.NumberTheory.EffectiveVojta.PolynomialCodes
public import OAI.NumberTheory.EffectiveVojta.FiniteTuples
public import OAI.NumberTheory.EffectiveVojta.Quotation

/-!
# Internal symbols for presentations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C) {F : Fam C} [∀ c, Field (F c)]

def evalCoeff (q : M.ty (Fam.quote Coeff)) (β : M.ty F) : M.ty F :=
  M.fn (Fam.quote Coeff ⟶ₛ F ⟶ₛ F) (tag% "geo.evalCoeff")
    (fun _ => Coeff.eval) q β

def evalPoly (p : M.ty (Fam.quote Poly)) (β : M.ty F) (xs : M.ty F.list) : M.ty F :=
  M.fn (Fam.quote Poly ⟶ₛ F ⟶ₛ F.list ⟶ₛ F) (tag% "geo.evalPoly")
    (fun _ => Poly.eval) p β xs

def eqs (ps : M.ty (Fam.quote (List Poly))) (β : M.ty F) (xs : M.ty F.list) : Prop :=
  M.fn (Fam.quote (List Poly) ⟶ₛ F ⟶ₛ F.list ⟶ₛ Fam.prop) (tag% "geo.eqs")
    (fun _ (ps : List Poly) β xs => ∀ p ∈ ps, p.eval β xs = 0) ps β xs

def evalRecipe (r : M.ty (Fam.quote Recipe)) (β : M.ty F) (xs ys : M.ty F.list) : Prop :=
  M.fn (Fam.quote Recipe ⟶ₛ F ⟶ₛ F.list ⟶ₛ F.list ⟶ₛ Fam.prop) (tag% "geo.evalRecipe")
    (fun _ r β xs ys => ys ∈ Recipe.eval r β xs) r β xs ys

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
