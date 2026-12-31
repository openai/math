module

public import OAI.NumberTheory.Langlands.ED.Curve
public import OAI.NumberTheory.Langlands.AG.Limits

/-! # Gaussian maps on the curve -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG Matrix

noncomputable section

variable [Curve] {d d' d'' : Type} {A B : CommAlgCat.{0} K0}

@[simp] lemma e_map_neg (f : A ⟶ B) (x : E A) : E.map f (-x) = -E.map f x :=
  map_neg (eMap f) x

@[simp] lemma e_map_sub (f : A ⟶ B) (x y : E A) : E.map f (x - y) = E.map f x - E.map f y :=
  map_sub (eMap f) x y

/-- Addition. -/
@[simps] def eAdd : E ×ₛ E ⟶ E where
  app x := x.1 + x.2
  naturality _ _ := (e_map_add ..).symm

/-- Subtraction. -/
@[simps] def eSub : E ×ₛ E ⟶ E where
  app x := x.1 - x.2
  naturality _ _ := (e_map_sub ..).symm

/-- Multiplication by a Gaussian integer. -/
@[simps] def eMul (a : GaussianInt) : E ⟶ E where
  app x := a • x
  naturality _ _ := (e_map_smul ..).symm

lemma eMul_mul (a b : GaussianInt) : eMul (a * b) = eMul b ≫ eMul a :=
  Space.hom_ext fun _ _ => mul_smul ..

@[simp] lemma eMul_one : eMul 1 = 𝟙 E := Space.hom_ext fun _ _ => one_smul ..

namespace EP

lemma eq_pi : EP d = Space.pi (fun _ : d => E) := rfl

@[simp] lemma proj_app (i : d) (x : EP d A) : (proj i).app x = x i := rfl

@[simp] lemma mul_app (a : GaussianInt) (x : EP d A) (i : d) :
    (mul a).app x i = a • x i := rfl

lemma mul_mul (a b : GaussianInt) : mul (d := d) (a * b) = mul b ≫ mul a :=
  Space.hom_ext fun _ _ => funext fun _ => mul_smul ..

@[simp] lemma mul_one : mul 1 = 𝟙 (EP d) := Space.hom_ext fun _ _ => funext fun _ => one_smul ..

lemma mul_proj (a : GaussianInt) (i : d) : mul a ≫ proj i = proj i ≫ eMul a := rfl

@[simp] lemma change_app [Fintype d'] (T : Matrix d d' GaussianInt) (x : EP d' A) (i : d) :
    (EP.change T).app x i = ∑ j, T i j • x j := rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma change_one [Fintype d] [DecidableEq d] :
    EP.change 1 = 𝟙 (EP d) := by
  refine Space.hom_ext fun _ _ => funext fun _ => ?_
  simp [Matrix.one_apply]

set_option backward.isDefEq.respectTransparency.types false in
lemma change_mul [Fintype d'] [Fintype d''] (T : Matrix d d' GaussianInt)
    (T' : Matrix d' d'' GaussianInt) :
    EP.change (T * T') = EP.change T' ≫ EP.change T := by
  refine Space.hom_ext fun _ _ => funext fun _ => ?_
  simp [Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
  exact Finset.sum_comm

/-- Evaluation on a Gaussian row. -/
def eval [Fintype d] (u : d → GaussianInt) : EP d ⟶ E :=
  EP.change (of (fun _ : Unit => u)) ≫ proj ()

@[simp] lemma eval_app [Fintype d] (u : d → GaussianInt) (x : EP d A) :
    (eval u).app x = ∑ i, u i • x i := rfl

lemma change_eval [Fintype d] [Fintype d'] (T : Matrix d d' GaussianInt) (u : d → GaussianInt) :
    EP.change T ≫ eval u = eval (u ᵥ* T) := by
  unfold eval
  rw [← Category.assoc, ← change_mul]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma mul_eval [Fintype d] (a : GaussianInt) (u : d → GaussianInt) :
    mul a ≫ eval u = eval u ≫ eMul a := by
  refine Space.hom_ext fun _ _ => ?_
  simp [Finset.smul_sum, smul_comm a]

end EP

end

end OAI.NumberTheory.Langlands.ED
