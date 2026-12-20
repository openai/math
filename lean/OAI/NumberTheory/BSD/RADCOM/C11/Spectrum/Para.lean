module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11

variable {G H V W : Type*} [AddCommGroup G] [AddCommGroup H]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Parallelogram identity. -/
def Para (f : G → V) : Prop :=
  ∀ x y, f (x+y) + f (x-y) = (2:ℝ) • (f x + f y)

/-- Polarization (normalized to agree on diagonal). -/
def polar (f : G → V) (x y : G) : V :=
  (1/2:ℝ) • (f (x+y) - f x - f y)

lemma plus_two_polar (f : G → V) (x y : G) :
    f x + f y + (2:ℝ) • polar f x y = f (x+y) := by
  unfold polar
  module

lemma polar_comm (f : G → V) (x y : G) : polar f x y = polar f y x := by
  unfold polar
  rw [add_comm x, sub_right_comm]

lemma polar_map (L : V →ₗ[ℝ] W) (f : G → V) (x y : G) :
    polar (fun x => L (f x)) x y = L (polar f x y) := by simp [polar]

namespace Para

variable {f : G → V}

lemma map (h : Para f) (L : V →ₗ[ℝ] W) : Para (fun x => L (f x)) :=
  fun x y => by simpa using congrArg L (h x y)

lemma comp (h : Para f) (g : H →+ G) : Para (fun x => f (g x)) :=
  fun x y => by dsimp only; rw [map_add, map_sub, h]

lemma zero (h : Para f) : f 0 = 0 := by
  have e := h 0 0
  rw [add_zero, sub_zero] at e
  linear_combination (norm := module) (-1/2:ℝ) • e

lemma neg (h : Para f) (x : G) : f (-x) = f x := by
  have e := h 0 x
  rw [zero_add, zero_sub, h.zero, zero_add, two_smul] at e
  exact add_left_cancel e

lemma polar_self (h : Para f) (x : G) : polar f x x = f x := by
  have e := h x x
  rw [sub_self, h.zero, add_zero] at e
  unfold polar
  rw [e]
  module

lemma cube (h : Para f) (x y z : G) :
    f (x+y+z) = f (x+y) + f (x+z) + f (y+z) - f x - f y - f z := by
  have h₂ := h (x+z) y
  have h₃ := h x (y-z)
  rw [add_right_comm x z] at h₂
  rw [← add_sub_assoc, sub_sub_eq_add_sub] at h₃
  linear_combination (norm := module)
    (1/2:ℝ) • h (x+y) z + (1/2:ℝ) • h₂ - (1/2:ℝ) • h₃ - h y z

lemma polar_add_left (h : Para f) (x y z : G) :
    polar f (x+y) z = polar f x z + polar f y z := by
  unfold polar
  rw [h.cube, ← smul_add]
  congr 1
  abel

lemma polar_add_right (h : Para f) (x y z : G) :
    polar f x (y+z) = polar f x y + polar f x z := by
  rw [polar_comm, h.polar_add_left, polar_comm _ y x, polar_comm _ z x]

def polarLeft (h : Para f) (z : G) : G →+ V where
  toFun := fun x => polar f x z
  map_zero' := by simp [polar, h.zero]
  map_add' x y := h.polar_add_left x y z

def polarRight (h : Para f) (x : G) : G →+ V where
  toFun := polar f x
  map_zero' := by simp [polar, h.zero]
  map_add' := h.polar_add_right x

lemma polar_zero_left (h : Para f) (z : G) :
    polar f 0 z = 0 :=
  map_zero (h.polarLeft z)

lemma polar_zero_right (h : Para f) (z : G) :
    polar f z 0 = 0 :=
  map_zero (h.polarRight z)

lemma polar_neg_left (h : Para f) (x z : G) :
    polar f (-x) z = -polar f x z :=
  map_neg (h.polarLeft z) x

lemma polar_neg_right (h : Para f) (z x : G) :
    polar f z (-x) = -polar f z x :=
  map_neg (h.polarRight z) x

lemma polar_sub_left (h : Para f) (x y z : G) :
    polar f (x - y) z = polar f x z - polar f y z :=
  map_sub (h.polarLeft z) x y

lemma polar_sub_right (h : Para f) (z x y : G) :
    polar f z (x - y) = polar f z x - polar f z y :=
  map_sub (h.polarRight z) x y

lemma polar_nsmul_left (h : Para f) (n : ℕ) (x z : G) :
    polar f (n • x) z = n • polar f x z :=
  map_nsmul (h.polarLeft z) n x

lemma polar_nsmul_right (h : Para f) (n : ℕ) (z x : G) :
    polar f z (n • x) = n • polar f z x :=
  map_nsmul (h.polarRight z) n x

lemma polar_zsmul_left (h : Para f) (n : ℤ) (x z : G) :
    polar f (n • x) z = n • polar f x z :=
  map_zsmul (h.polarLeft z) n x

lemma polar_zsmul_right (h : Para f) (n : ℤ) (z x : G) :
    polar f z (n • x) = n • polar f z x :=
  map_zsmul (h.polarRight z) n x

lemma polar_sum_left (h : Para f) {ι : Type*} (s : Finset ι) (a : ι → G) (z : G) :
    polar f (∑ i ∈ s, (a i)) z = ∑ i ∈ s, polar f (a i) z :=
  map_sum (h.polarLeft z) a s

lemma polar_sum_right (h : Para f) {ι : Type*} (s : Finset ι) (a : ι → G) (z : G) :
    polar f z (∑ i ∈ s, (a i)) = ∑ i ∈ s, polar f z (a i) :=
  map_sum (h.polarRight z) a s

lemma nsmul (h : Para f) (n : ℕ) (x : G) :
    f (n • x) = (n:ℝ)^2 • f x := by
  rw [← h.polar_self (n • x), h.polar_nsmul_left, h.polar_nsmul_right, h.polar_self,
    pow_two, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

lemma zsmul (h : Para f) (n : ℤ) (x : G) :
    f (n • x) = (n:ℝ)^2 • f x := by
  rw [← h.polar_self (n • x), h.polar_zsmul_left, h.polar_zsmul_right, h.polar_self,
    pow_two, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]

lemma sum (h : Para f) {ι : Type*} (s : Finset ι) (x : ι → G) :
    f (∑ i ∈ s, x i) = ∑ i ∈ s, ∑ j ∈ s, polar f (x i) (x j) := by
  rw [← h.polar_self (∑ i ∈ s, x i), h.polar_sum_left]
  simp only [h.polar_sum_right]

section Nonneg

variable {p : G → ℝ}

/-- Cauchy-Schwarz for a positive semidefinite quadratic on an abelian group. -/
lemma polar_sq_le (h : Para p) (hp : ∀ x, 0 ≤ p x) (x y : G) :
    polar p x y ^ 2 ≤ p x * p y := by
  suffices d : discrim (p x) (2 * polar p x y) (p y) ≤ 0 by
    unfold discrim at d
    linarith only [d]
  apply discrim_le_zero
  intro t
  refine Rat.denseRange_cast.induction_on t (isClosed_le continuous_const (by fun_prop)) ?_
  intro q
  have hden : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have heq : (q:ℝ) * q.den = q.num := by
    rw [Rat.cast_def, div_mul_cancel₀ _ hden.ne']
  apply nonneg_of_mul_nonneg_left (b := (q.den:ℝ)^2) _ (sq_pos_of_pos hden)
  have e := hp (q.num • x + q.den • y)
  rw [← plus_two_polar p, h.zsmul, h.nsmul, h.polar_zsmul_left, h.polar_nsmul_right] at e
  simp only [smul_eq_mul, zsmul_eq_mul, nsmul_eq_mul, ← heq] at e
  linear_combination e

lemma polar_zero (h : Para p) (hp : ∀ x, 0 ≤ p x) {y} (hy : p y = 0) (x : G) :
    polar p x y = 0 := by
  simpa [hy] using h.polar_sq_le hp x y

lemma add_null (h : Para p) (hp : ∀ x, 0 ≤ p x) {y} (hy : p y = 0) (x : G) :
    p (x + y) = p x := by
  rw [← plus_two_polar p, h.polar_zero hp hy, smul_zero, hy, add_zero, add_zero]

lemma eq_of_sub_null (h : Para p) (hp : ∀ x, 0 ≤ p x) {x y} (hy : p (x-y) = 0) :
    p x = p y := by
  simpa using h.add_null hp hy y

lemma sum_null (h : Para p) (hp : ∀ x, 0 ≤ p x)
    {ι : Type*} {s : Finset ι} {x : ι → G}
    (hx : ∀ i ∈ s, p (x i) = 0) :
    p (∑ i ∈ s, x i) = 0 := by
  rw [h.sum]
  exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun j hj => h.polar_zero hp (hx j hj) _

end Nonneg

end Para

end OAI.NumberTheory.BSD.RADCOM.C11
