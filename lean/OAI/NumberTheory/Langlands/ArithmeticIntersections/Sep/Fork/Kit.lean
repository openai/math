module

import OAI.NumberTheory.Langlands.BTMetric

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.BuildAPI
public import OAI.NumberTheory.Langlands.Row.Fork
public import OAI.NumberTheory.Langlands.LMS.Hom
import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# Grading facts at binary forks and generation in a metric system

Local interface for the route step. `Kit`: gradient at a fork, elementary
fork identities, generation/determination properties and extremal purity.
The fields break upstream dependencies into a lightweight Prop.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Fork

open scoped Ac
set_option autoImplicit false
variable {C : Ac.{0}} [Tensor C] [Rows C] (S T : LMS C)

section
variable {A B : Row C}

/-- Total rank. -/
def val (x : S A) : ℝ := A.dim * rk x

def pr (p : A.Fork) (x : S A) : S p.L := S.proj p.same (S.act p.iso x)
def rs (p : A.Fork) (x : S A) : S p.R := S.rest p.same (S.act p.iso x)

theorem toll_eq_val (p : A.Fork) (x : S A) : toll S x p = val S (pr S p x) := rfl

def axis (h : A.Same B) : h.sum.Fork := ⟨_, _, h, .refl _⟩

end

/-- Basic-operation closure. -/
structure Seed (P : ∀ {A}, S A → Prop) : Prop where
  zero (A) : P (0 : S A)
  shift {A} {x : S A} (t) : P x → P (shift x t)
  act {A B} {x : S A} (e : A.Iso B) : P x → P (S.act e x)
  sum {A B} {x : S A} {y : S B} (h : A.Same B) : P x → P y → P (S.sum h x y)
  mul {A B} {x : S A} {y : S B} : P x → P y → P (S.mul x y)

/-- Stability under grading and limits. -/
structure Stable (Q : ∀ {A}, S A → Prop) : Prop where
  pr {A : Row C} (p : A.Fork) {x} : Q x → Q (pr S p x)
  rs {A : Row C} (p : A.Fork) {x} : Q x → Q (rs S p x)
  closed (A) : IsClosed {x : S A | Q x}

def ContinuousMap (f : S.Hom T) : Prop :=
  ∀ A, Continuous (fun x : S A => f x)

structure Calculus : Prop where
  split {A : Row C} (p : A.Fork) (x : S A) :
    toll S x p + val S (rs S p x) = val S x
  pushed {A : Row C} (p : A.Fork) (x : S A) :
    Charts.Volume.Pushed S p.proj x (pr S p x)
  continuous_pr {A : Row C} (p : A.Fork) : Continuous (pr S p)
  graft {A : Row C} (p : A.Fork) (q : p.L.Fork) (x : S A) :
    pr S (p.graft q) x = pr S q (pr S p x)
  attach {A : Row C} (p : A.Fork) (q : p.R.Fork) (x : S A) :
    rs S (p.attach q) x = rs S q (rs S p x)
  pr_left {A B} (p : B.Fork) (x : S A) (y : S B) :
    pr S (p.mulLeft A) (S.mul x y) = S.mul x (pr S p y)
  rs_left {A B} (p : B.Fork) (x : S A) (y : S B) :
    rs S (p.mulLeft A) (S.mul x y) = S.mul x (rs S p y)
  pr_right {A B} (p : A.Fork) (x : S A) (y : S B) :
    pr S (p.mulRight B) (S.mul x y) = S.mul (pr S p x) y

structure Natural (f : S.Hom T) : Prop where
  map_pr {A : Row C} (p : A.Fork) (x : S A) : f (pr S p x) = pr T p (f x)
  map_rs {A : Row C} (p : A.Fork) (x : S A) : f (rs S p x) = rs T p (f x)

/-- Demi-extremality suffices. -/
def PureCriterion : Prop :=
  (∀ {T U : LMS C} (f : S.Hom T) (g : S.Hom U), ContinuousMap S T f → ContinuousMap S U g →
    (∀ {A} (x : S A), rk (f x) + rk (g x) = 2 * rk x) →
    ∀ {A} (x : S A), rk (f x) = rk (g x)) → S.Pure

/-- Generation by points in `P`. -/
def Cut (P : ∀ {A}, S A → Prop) : Prop :=
  ∃ (T : LMS C) (e : T.Embedding S),
    (∀ {A} (x : S A), P x → ∃ y, e y = x) ∧ T.Generates (fun y => P (e y))

/-- If related points have matching fork prices and generate the source, embed. -/
def Determines : Prop :=
  ∀ (T : LMS C) (R : LMS.Rel S T),
    (∀ {A} {x : S A} {y}, R.has x y → val S x = val T y ∧
      ∀ p, toll S x p = toll T y p) →
    S.Generates (fun x => ∃ y, R.has x y) →
    ∃ e : S.Embedding T, ∀ {A} {x : S A} {y}, R.has x y → e x = y

def ByGrading : Prop :=
  ∀ {P Q : ∀ {A}, S A → Prop}, Seed S P → S.Generates P → Stable S Q →
    (∀ {A} {x : S A}, P x → Q x) → ∀ {A} (x : S A), Q x

class Kit : Prop where
  laws {C : Ac.{0}} [Tensor C] [Rows C] (S : LMS C) : Calculus S
  natural {C : Ac.{0}} [Tensor C] [Rows C] {S T : LMS C} (f : S.Hom T) :
    ContinuousMap S T f → Natural S T f
  pure {C : Ac.{0}} [Tensor C] [Rows C] (S : LMS C) : PureCriterion S
  cut {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} (P) : Cut S P
  determines {C : Ac.{0}} [Tensor C] [Rows C] (S : LMS C) : Determines S
  byGrading {C : Ac.{0}} [Tensor C] [Rows C] (S : LMS C) : ByGrading S

variable {A B : Row C}

theorem mul_val (x : S A) (y : S B) :
    val S (S.mul x y) = B.dim * val S x + A.dim * val S y := by
  rw [val, S.rk_mul, Row.dim_mul, val, val]
  ring


theorem continuous_val : Continuous (fun x : S A => val S x) :=
  continuous_const.mul BTMetric.continuous_rk

variable [Kit]

theorem continuous_toll (p : A.Fork) : Continuous (fun x => toll S x p) :=
  (continuous_val S).comp ((Kit.laws S).continuous_pr p)

theorem toll_graft (p : A.Fork) (q : p.L.Fork) (x : S A) :
    toll S x (p.graft q) = toll S (pr S p x) q := by
  rw [toll_eq_val, (Kit.laws S).graft]; rfl

theorem toll_attach (p : A.Fork) (q : p.R.Fork) (x : S A) :
    toll S x (p.attach q) = toll S x p + toll S (rs S p x) q := by
  erw [← add_left_inj (val S (rs S (p.attach q) x)),
    (Kit.laws S).split, (Kit.laws S).attach, add_assoc, (Kit.laws S).split, (Kit.laws S).split]

/-- The harmonic equality at the heart of the polar argument. -/
theorem harmonic (p : A.Fork) (x : S A) :
    toll S (S.mul x x) p.either + toll S (S.mul x x) p.both =
      2 * (A.dim * toll S x p + p.L.dim * val S x) := by
  let k := Kit.laws S
  erw [Row.Fork.either, toll_attach, k.rs_left, Row.Fork.both, toll_graft, k.pr_left,
    toll_eq_val, k.pr_left, mul_val, toll_eq_val, k.pr_right, mul_val,
    toll_eq_val, k.pr_right, mul_val]
  have h := k.split p x
  rw [toll_eq_val] at h ⊢
  have d : p.L.dim + p.R.dim = A.dim := by rw [← Row.dim_sum p.same,p.iso.dim_eq]
  rw [← d, ← h]
  ring

variable {S T} (e : S.Embedding T)

theorem emb_pr (p : A.Fork) (x : S A) : e (pr S p x) = pr T p (e x) :=
  (Kit.natural e.toHom e.continuous).map_pr p x

theorem emb_rs (p : A.Fork) (x : S A) : e (rs S p x) = rs T p (e x) :=
  (Kit.natural e.toHom e.continuous).map_rs p x

omit [Kit] in
theorem emb_val (x : S A) : val S x = val T (e x) := by
  rw [val,val,e.rk_map]

theorem emb_toll (x : S A) (p : A.Fork) : toll S x p = toll T (e x) p := by
  rw [toll_eq_val, toll_eq_val, emb_val e, emb_pr]

open Charts.Volume in
theorem pushed_iff (p : A.Fork) (x : S A) (y : S p.L) :
    Pushed S p.proj x y ↔ y = pr S p x := by
  have h := (Kit.laws S).pushed p x
  exact ⟨fun k => le_antisymm (k.2 _ h.1) (h.2 _ k.1), fun eq => eq.symm ▸ h⟩

end Fork
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
