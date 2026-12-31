module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Numerical

/-!
# Kernel actions by the Künneth isomorphism

Left factor = source, right factor = target.
Work in arbitrary input and output degrees; for cycles of a fixed
dimension and the relevant smooth projective spaces there is
a unique possible output degree.

Normalization: pull the input back from the left factor, multiply
by the kernel class, integrate out left factor.
We also define external integration (Künneth product); using this
we do not need a comparison of product traces.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {K R : Type} [Field K] [Field R]
variable {X Y Z : Over (spec K)} {i j k : ℕ}
variable (T : HTheory K R)

def redirect (X : Over (spec K)) (i j : ℕ) : T.H X i →ₗ[R] T.H X j :=
  if h : i = j then h ▸ (LinearMap.id : T.H X i →ₗ[R] T.H X i) else 0

@[simp] lemma redirect_self (i : ℕ) : T.redirect X i i = .id := by simp [redirect]

lemma redirect_zero (e : i ≠ j) : T.redirect X i j = 0 := by simp [redirect,e]

/-- Integral extended by zero to all degrees. -/
def integ (X : Over (spec K)) (d i : ℕ) : T.H X i →ₗ[R] R :=
  (T.integral X d).comp (T.redirect X i _)

@[simp] lemma integ_self (X : Over (spec K)) (d : ℕ) :
    T.integ X d (2*d) = T.integral X d := by simp [integ]

lemma integ_zero {d : ℕ} (e : i ≠ 2*d) : T.integ X d i = 0 :=
  by simp [integ, T.redirect_zero e]


open Classical in
def removeLeft (l : Z ⟶ X) (r : Z ⟶ Y) (d i j : ℕ) :
    T.H Z i →ₗ[R] T.H Y j :=
  if h : GMod.Kunneth (T.cross l r) then
    h.desc fun {a b} _ => (T.integ X d a).smulRight (T.redirect Y b j)
  else 0

def external (l : Z ⟶ X) (r : Z ⟶ Y) (d d' k : ℕ) : T.H Z k →ₗ[R] R :=
  (T.integral Y d').comp (T.removeLeft l r d _ _)

def operator (l : Z ⟶ X) (r : Z ⟶ Y) (d k i j : ℕ) :
    T.H Z k →ₗ[R] T.H X i →ₗ[R] T.H Y j :=
  (((T.H Z).cup rfl).comp (T.pull l i)).flip.compr₂ (T.removeLeft l r d (i+k) j)

lemma operator_eq (l : Z ⟶ X) (r : Z ⟶ Y) (d k i j : ℕ)
    (z : T.H Z k) (x : T.H X i) :
    T.operator l r d k i j z x =
      T.removeLeft l r d _ j ((T.H Z).cup rfl (T.pull l i x) z) :=
  rfl

variable {l : Z ⟶ X} {r : Z ⟶ Y}
variable (h : GMod.Kunneth (T.cross l r))
include h

lemma removeLeft_cross (d j : ℕ) {a b k : ℕ} (e : a+b=k)
    (x : T.H X a) (y : T.H Y b) :
    T.removeLeft l r d k j (T.cross l r e x y) =
      T.integ X d _ x • T.redirect Y _ j y := by
  simp [removeLeft,h]


lemma external_cross (d d' : ℕ) {a b k : ℕ} (e : a+b=k)
    (x : T.H X a) (y : T.H Y b) :
    T.external l r d d' k (T.cross l r e x y) =
      T.integ X d _ x * T.integ Y d' _ y := by
  rw [external, LinearMap.comp_apply, T.removeLeft_cross h,map_smul]
  rfl

lemma operator_cross (d i j : ℕ) {a b k : ℕ} (e : a+b=k)
    (x : T.H X a) (y : T.H Y b) (v : T.H X i) :
    T.operator l r d k i j (T.cross l r e x y) v =
      T.integ X d _ ((T.H X).cup rfl v x) • T.redirect Y _ j y := by
  have e' : i+a+b = i+k := by omega
  rw [operator_eq, ← T.removeLeft_cross h d j e']
  congr 1
  simp only [cross,GAlg.cross_apply,GAlg.Hom.map_cup]
  exact ((T.H Z).cup_assoc rfl e' e _ _ _).symm

lemma operator_zero (d k i j : ℕ) (e : i+k ≠ 2*d+j) (z : T.H Z k) :
    T.operator l r d k i j z = 0 := by
  induction z using h.induction with
  | zero => simp
  | add _ _ hz hz' => rw [map_add,hz,hz',zero_add]
  | @pure a b e' x y =>
    ext v
    rw [T.operator_cross h]
    by_cases hb : b = j
    · rw [T.integ_zero (by omega)]
      simp
    · rw [T.redirect_zero hb]
      simp

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
