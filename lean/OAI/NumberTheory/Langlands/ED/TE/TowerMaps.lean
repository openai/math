module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import OAI.NumberTheory.Langlands.ED.CurveMaps
public import OAI.NumberTheory.Langlands.ED.Tower

/-! # Gaussian maps on the tower -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED.TE

open CategoryTheory AG Matrix

noncomputable section

variable [Curve] {d d' d'' : Type} {A : CommAlgCat.{0} K0}

@[simp] lemma level_app (n : ℕ) (x : TE d A) (i : d) :
    (level n).app x i = x i (n : GaussRat)⁻¹ := rfl

@[simp] lemma eval_app [Fintype d] (u : d → GaussRat) (x : TE d A) :
    (eval u).app x = ∑ i, x i (u i) := rfl

@[simp] lemma restrict_app (f : d → d') (x : TE d' A) (i : d) :
    (TE.restrict f).app x i = x (f i) := rfl

@[simp] lemma change_one [Fintype d] [DecidableEq d] :
    TE.change 1 = 𝟙 (TE d) := by
  refine Space.hom_ext fun _ x => funext fun i => LinearMap.ext fun t => ?_
  simp [Matrix.one_apply, apply_ite]

lemma change_mul [Fintype d'] [Fintype d''] (T : Matrix d d' GaussRat)
    (T' : Matrix d' d'' GaussRat) :
    TE.change (T * T') = TE.change T' ≫ TE.change T := by
  refine Space.hom_ext fun _ x => funext fun i => LinearMap.ext fun t => ?_
  simp [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [mul_left_comm, mul_assoc]

lemma change_eval [Fintype d] [Fintype d'] (T : Matrix d d' GaussRat) (u : d → GaussRat) :
    TE.change T ≫ eval u = eval (u ᵥ* T) := by
  refine Space.hom_ext fun _ x => ?_
  simp [vecMul, dotProduct, mul_comm]
  exact Finset.sum_comm

set_option backward.isDefEq.respectTransparency.types false in
lemma eval_add [Fintype d] (u v : d → GaussRat) :
    eval (u + v) = Space.prod.lift (eval u) (eval v) ≫ eAdd := by
  refine Space.hom_ext fun _ x => ?_
  simp [Finset.sum_add_distrib]

set_option backward.isDefEq.respectTransparency.types false in
lemma eval_sub [Fintype d] (u v : d → GaussRat) :
    eval (u - v) = Space.prod.lift (eval u) (eval v) ≫ eSub := by
  refine Space.hom_ext fun _ x => ?_
  simp [Finset.sum_sub_distrib]

lemma eval_smul [Fintype d] (a : GaussianInt) (u : d → GaussRat) :
    eval (a • u) = eval u ≫ eMul a := by
  refine Space.hom_ext fun _ x => ?_
  simp [Finset.smul_sum]

lemma level_proj [Fintype d] [DecidableEq d] (n : ℕ) (i : d) :
    level n ≫ EP.proj i = eval (Pi.single i (n : GaussRat)⁻¹) := by
  refine Space.hom_ext fun _ x => ?_
  simp [Pi.single_apply, apply_ite]

set_option backward.isDefEq.respectTransparency.types false in
lemma level_eval [Fintype d] (n : ℕ) (u : d → GaussianInt) :
    level n ≫ EP.eval u = eval (fun i => u i • (n : GaussRat)⁻¹) := by
  refine Space.hom_ext fun _ x => ?_
  simp

set_option backward.isDefEq.respectTransparency.types false in
lemma level_change [Fintype d'] (n : ℕ) (T : Matrix d d' GaussianInt) :
    level n ≫ EP.change T = TE.change (T.map GaussRat.ofInt) ≫ level n := by
  refine Space.hom_ext fun _ x => funext fun i => ?_
  simp only [Space.comp_app, EP.change_app, level_app, change_app]
  exact Finset.sum_congr rfl fun j _ => (map_smul (x j) (T i j) _).symm

lemma restrict_eq_change [Fintype d'] [DecidableEq d'] (f : d → d') :
    TE.restrict f = TE.change (of fun i => Pi.single (f i) 1) := by
  refine Space.hom_ext fun _ x => funext fun i => LinearMap.ext fun t => ?_
  simp [Pi.single_apply, apply_ite]

lemma change_fromCols_left [Fintype d] [Fintype d'] [DecidableEq d] :
    TE.change (fromCols (1 : Matrix d d GaussRat) (0 : Matrix d d' GaussRat)) =
      TE.restrict Sum.inl := by
  refine Space.hom_ext fun _ x => funext fun i => LinearMap.ext fun t => ?_
  simp [Fintype.sum_sum_type, Matrix.one_apply, apply_ite]

lemma change_fromCols_right [Fintype d] [Fintype d'] [DecidableEq d] :
    TE.change (fromCols (0 : Matrix d d' GaussRat) (1 : Matrix d d GaussRat)) =
      TE.restrict Sum.inr := by
  refine Space.hom_ext fun _ x => funext fun i => LinearMap.ext fun t => ?_
  simp [Fintype.sum_sum_type, Matrix.one_apply, apply_ite]

/-- Product decomposition. -/
def sumIso (d d' : Type) : TE (d ⊕ d') ≅ TE d ×ₛ TE d' where
  hom := Space.prod.lift (TE.restrict Sum.inl) (TE.restrict Sum.inr)
  inv :=
    { app := fun x => Sum.elim x.1 x.2
      naturality := fun _ _ => funext (by rintro (_ | _) <;> rfl) }
  hom_inv_id := Space.hom_ext fun _ x => funext (by rintro (_ | _) <;> rfl)
  inv_hom_id := rfl

/-- Scaling by a Gaussian rational. -/
def scale (a : GaussRat) : TE d ⟶ TE d where
  app x i := (x i).comp (LinearMap.mulLeft _ a)
  naturality _ _ := rfl

@[simp] lemma scale_app (a : GaussRat) (x : TE d A) (i : d) (t : GaussRat) :
    (scale a).app x i t = x i (a * t) := rfl

lemma scale_mul (a b : GaussRat) :
    scale (d := d) (a * b) = scale a ≫ scale b := by
  refine Space.hom_ext fun _ x => funext fun i => LinearMap.ext fun t => ?_
  simp [mul_assoc]

@[simp] lemma scale_one : scale 1 = 𝟙 (TE d) := by
  refine Space.hom_ext fun _ x => funext fun i => LinearMap.ext fun t => ?_
  simp

lemma isIso_scale {a : GaussRat} (ha : a ≠ 0) : IsIso (scale (d := d) a) :=
  ⟨scale a⁻¹, by simp [← scale_mul, ha], by simp [← scale_mul, ha]⟩

lemma scale_eval [Fintype d] (a : GaussRat) (u : d → GaussRat) :
    scale a ≫ eval u = eval (a • u) := rfl

lemma scale_eq_change [Fintype d] [DecidableEq d] (a : GaussRat) :
    scale (d := d) a = TE.change (a • (1 : Matrix d d GaussRat)) := by
  refine Space.hom_ext fun _ x => funext fun i => LinearMap.ext fun t => ?_
  simp [Matrix.one_apply, apply_ite]

lemma level_eq_scale (n : ℕ) :
    level (d := d) n = scale (n : GaussRat)⁻¹ ≫ level 1 := by
  refine Space.hom_ext fun _ x => funext fun i => ?_
  simp

end

end OAI.NumberTheory.Langlands.ED.TE
