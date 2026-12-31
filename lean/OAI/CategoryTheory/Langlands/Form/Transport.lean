module

public import OAI.CategoryTheory.Langlands.Form.Fraction
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Transport of formulas
Naturality of expression evaluation in additive functors; substitution of terms;
the fraction criterion for all expressions in fractions.
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.Form

open _root_.CategoryTheory Limits
open scoped ZeroObject

variable {G H : Type*} [Quiver G] {x y : Term G}

section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
  {M : G ⥤q C} {N : G ⥤q D} (F : C ⥤ D) [F.Additive]
  (e : ∀ t : G, F.obj (M.obj t) ≅ N.obj t)

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

/-- Extend objectwise isomorphisms to terms, via the additivity isomorphisms. -/
def Term.mapIso : (t : Term G) → F.obj (t.eval M) ≅ t.eval N
  | var t => e t
  | zero => F.mapZeroObject
  | sum t u => F.mapBiprod _ _ ≪≫ biprod.mapIso t.mapIso u.mapIso

lemma Expr.map_eval (a : Expr x y)
    (he : ∀ {s t : G} (f : s ⟶ t), F.map (M.map f) ≫ (e t).hom = (e s).hom ≫ N.map f) :
    F.map (a.eval M) ≫ (y.mapIso F e).hom = (x.mapIso F e).hom ≫ a.eval N := by
  induction a with
  | edge f => exact he f
  | zero => simp [eval]
  | id => simp [eval]
  | add a b ha hb => simp only [eval, F.map_add, Preadditive.add_comp, Preadditive.comp_add, ha, hb]
  | neg a ha => simp [eval, ha]
  | comp a b ha hb => rw [eval, eval, F.map_comp, Category.assoc, hb, reassoc_of% ha]
  | lift a b ha hb =>
    rw [eval, eval, Term.mapIso]
    simp only [Term.eval, Iso.trans_hom]
    rw [← Category.assoc, biprod.map_lift_mapBiprod]
    ext <;> simp [ha, hb]
  | desc a b ha hb =>
    rw [eval, eval]
    conv_rhs => rw [Term.mapIso]
    simp only [Term.eval, Iso.trans_hom]
    rw [← biprod.mapBiprod_hom_desc, Category.assoc, Category.assoc]
    congr 1
    ext <;> simp [ha, hb]

end

variable (ρ : G → Term H)

def Term.sub : Term G → Term H
  | var t => ρ t
  | zero => zero
  | sum t u => sum t.sub u.sub

variable [Quiver H]

section
variable (σ : ∀ {s t : G}, (s ⟶ t) → Expr (ρ s) (ρ t))

def Expr.sub : {x y : Term G} → Expr x y → Expr (x.sub ρ) (y.sub ρ)
  | _, _, edge f => σ f
  | _, _, zero => zero
  | _, _, id _ => id _
  | _, _, comp a b => comp a.sub b.sub
  | _, _, add a b => add a.sub b.sub
  | _, _, neg a => neg a.sub
  | _, _, lift a b => lift a.sub b.sub
  | _, _, desc a b => desc a.sub b.sub

end

section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
  {M : G ⥤q C} (N : H ⥤q D)
  (σ : ∀ {s t : G}, (s ⟶ t) → ((ρ s).eval N ⟶ (ρ t).eval N))

/-- Evaluate with generators assigned the indicated maps. -/
def Expr.subEval : {x y : Term G} → Expr x y → ((x.sub ρ).eval N ⟶ (y.sub ρ).eval N)
  | _, _, edge f => σ f
  | _, _, zero => 0
  | _, _, id _ => 𝟙 _
  | _, _, comp a b => a.subEval ≫ b.subEval
  | _, _, add a b => a.subEval + b.subEval
  | _, _, neg a => -a.subEval
  | _, _, lift a b => biprod.lift a.subEval b.subEval
  | _, _, desc a b => biprod.desc a.subEval b.subEval

set_option backward.isDefEq.respectTransparency.types false in
lemma Expr.eval_sub (a : Expr x y) (τ : ∀ {s t : G}, (s ⟶ t) → Expr (ρ s) (ρ t)) :
    (a.sub ρ τ).eval N = a.subEval ρ N (fun f => (τ f).eval N) := by
  induction a <;> simp only [sub, eval, subEval, *]; rfl

variable (F : C ⥤ D) [F.Additive]
  (e : ∀ t : G, F.obj (M.obj t) ≅ (ρ t).eval N)

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

def Term.subIso : (t : Term G) → F.obj (t.eval M) ≅ (t.sub ρ).eval N
  | var t => e t
  | zero => F.mapZeroObject
  | sum t u => F.mapBiprod _ _ ≪≫ biprod.mapIso t.subIso u.subIso

lemma Expr.map_subEval (a : Expr x y)
    (he : ∀ {s t : G} (f : s ⟶ t), F.map (M.map f) ≫ (e t).hom = (e s).hom ≫ σ f) :
    F.map (a.eval M) ≫ (y.subIso ρ N F e).hom =
      (x.subIso ρ N F e).hom ≫ a.subEval ρ N σ := by
  induction a with
  | edge f => exact he f
  | zero => simp [eval, subEval]
  | id => simp [eval, subEval]
  | add a b ha hb => simp only [eval, subEval, F.map_add, Preadditive.add_comp, Preadditive.comp_add, ha, hb]
  | neg a ha => simp [eval, subEval, ha]
  | comp a b ha hb => rw [eval, subEval, F.map_comp, Category.assoc, hb, reassoc_of% ha]
  | lift a b ha hb =>
    rw [eval, subEval, Term.subIso]
    simp only [Term.sub, Term.eval, Iso.trans_hom]
    rw [← Category.assoc, biprod.map_lift_mapBiprod]
    ext <;> simp [ha, hb]
  | desc a b ha hb =>
    rw [eval, subEval]
    conv_rhs => rw [Term.subIso]
    simp only [Term.sub, Term.eval, Iso.trans_hom]
    rw [← biprod.mapBiprod_hom_desc, Category.assoc, Category.assoc]
    congr 1
    ext <;> simp [ha, hb]

end

section
variable {I : Type*} {D : I → Type*} [∀ i, Category* (D i)] [∀ i, Preadditive (D i)]
  [∀ i, HasZeroObject (D i)] [∀ i, HasBinaryBiproducts (D i)]

lemma Fraction.subEval (N : ∀ i, H ⥤q D i)
    (σ : ∀ (i : I) {s t : G}, (s ⟶ t) → ((ρ s).eval (N i) ⟶ (ρ t).eval (N i)))
    (hs : ∀ {s t : G} (f : s ⟶ t), Fraction N (ρ s) (ρ t) (fun i => σ i f))
    (a : Expr x y) :
    Fraction N (x.sub ρ) (y.sub ρ) (fun i => a.subEval ρ (N i) (σ i)) := by
  induction a with
  | edge f => exact hs f
  | zero => exact zero _ _ _
  | id => exact id _ _
  | comp a b ha hb => exact ha.comp hb
  | add a b ha hb => exact ha.add hb
  | neg a ha => exact ha.neg
  | lift a b ha hb => exact ha.lift hb
  | desc a b ha hb => exact ha.desc hb

end

end OAI.CategoryTheory.Langlands.Form
