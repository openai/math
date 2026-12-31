module

public import OAI.NumberTheory.Langlands.ED.Taylor
public import Mathlib.Topology.Instances.Matrix

/-!
# The rectangular law

Consequences of rank-one affinity: rank-one differentiation, exterior
relations. The `dxy` API includes linearity in the **polynomial** even
without the `Rect` hypothesis. `dxy` commutes with itself. Core module
on complex matrices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open Matrix
open scoped ComplexConjugate

variable {d : Type}

section Directions

variable (x x' y y' : d → ℂ)

theorem dir_apply (i j : d) : dir x y i j = conj (y i) * x j := rfl

theorem dir_self : dir x x = (Width.sq x).val := rfl

theorem conjTranspose_dir : (dir x y)ᴴ = dir y x := by
  ext
  simp [dir_apply, mul_comm]

theorem star_dir : star (dir x y) = dir y x := conjTranspose_dir x y

@[simp] theorem dir_zero_left : dir 0 y = 0 := by
  ext; simp [dir_apply]

@[simp] theorem dir_zero_right : dir x 0 = 0 := by
  ext; simp [dir_apply]

theorem dir_add_left : dir (x + x') y = dir x y + dir x' y := by
  ext; simp [dir_apply, mul_add]

theorem dir_add_right : dir x (y + y') = dir x y + dir x y' := by
  ext; simp [dir_apply, add_mul]

theorem dir_smul_left (c : ℂ) : dir (c • x) y = c • dir x y := by
  ext; simp [dir_apply]; ring

theorem dir_smul_right (c : ℂ) : dir x (c • y) = conj c • dir x y := by
  ext; simp [dir_apply]; ring

@[fun_prop]
theorem continuous_dir {α : Type*} [TopologicalSpace α] {x y : α → d → ℂ}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun a => dir (x a) (y a)) := by
  apply continuous_matrix
  intro i j
  simp only [dir_apply]
  fun_prop

end Directions

section Operators

variable (x y : d → ℂ) (P Q : Matrix d d ℂ → ℂ)

theorem dxy_zero : dxy x y 0 = 0 := by
  ext; simp [dxy]

theorem dxy_add : dxy x y (P + Q) = dxy x y P + dxy x y Q := by
  ext; simp only [dxy, Pi.add_apply]; ring

theorem dxy_smul (c : ℂ) : dxy x y (c • P) = c • dxy x y P := by
  ext; simp [dxy, mul_sub]

/-- Rank-one differentiation as linear endomorphism of functions. -/
def dxyL : Module.End ℂ (Matrix d d ℂ → ℂ) where
  toFun := dxy x y
  map_add' := dxy_add x y
  map_smul' c P := dxy_smul x y P c

theorem dxy_neg : dxy x y (-P) = -dxy x y P :=
  (dxyL x y).map_neg P

theorem dxy_sub : dxy x y (P - Q) = dxy x y P - dxy x y Q :=
  (dxyL x y).map_sub P Q

@[simp] theorem dxy_zero_left : dxy 0 y P = 0 := by ext; simp [dxy]

@[simp] theorem dxy_zero_right : dxy x 0 P = 0 := by ext; simp [dxy]

theorem dxy_comm (u v : d → ℂ) :
    dxy x y (dxy u v P) = dxy u v (dxy x y P) := by
  ext W
  rw [dxy, dxy, dxy, dxy, dxy, dxy, add_right_comm W]
  ring

theorem dxy_translate (V : Matrix d d ℂ) :
    dxy x y (fun W => P (W + V)) = fun W => dxy x y P (W + V) := by
  ext W
  rw [dxy, dxy, add_right_comm]

end Operators

namespace Rect

variable {P Q : Matrix d d ℂ → ℂ}

theorem const (c : ℂ) : Rect (fun _ : Matrix d d ℂ => c) where
  poly := .const c
  aff := by simp

theorem add (hp : Rect P) (hq : Rect Q) : Rect (P + Q) where
  poly := hp.poly.add hq.poly
  aff W x y t := by
    simp only [Pi.add_apply]
    rw [hp.aff, hq.aff]
    ring

theorem sub (hp : Rect P) (hq : Rect Q) : Rect (P - Q) where
  poly := hp.poly.sub hq.poly
  aff W x y t := by
    simp only [Pi.sub_apply]
    rw [hp.aff, hq.aff]
    ring

theorem smul (hp : Rect P) (c : ℂ) : Rect (c • P) where
  poly := hp.poly.cmul c
  aff W x y t := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hp.aff]
    ring

theorem translate (hp : Rect P) (V : Matrix d d ℂ) :
    Rect (fun W => P (W + V)) where
  poly := hp.poly.translate _
  aff W x y t := by rw [add_right_comm, hp.aff, add_right_comm W V]

theorem deriv (hp : Rect P) (x y : d → ℂ) : Rect (dxy x y P) :=
  (hp.translate _).sub hp

theorem line (hp : Rect P) (W : Matrix d d ℂ) (x y : d → ℂ) (t : ℂ) :
    P (W + t • dir x y) = P W + t * dxy x y P W :=
  hp.aff ..

theorem two_lines (hp : Rect P) (W : Matrix d d ℂ) (x y u v : d → ℂ) (s t : ℂ) :
    P (W + s • dir x y + t • dir u v) =
      P W + s * dxy x y P W + t * dxy u v P W + s * t * dxy x y (dxy u v P) W := by
  rw [hp.line, hp.line, (hp.deriv _ _).line]
  ring

theorem diff (hp : Rect P) (W : Matrix d d ℂ) (x y : d → ℂ) :
    hp.poly.diff W (dir x y) = dxy x y P W := by
  rw [Poly.diff_apply]
  exact (Poly.rayCoeff_of_affine (hp.line W x y)).1

theorem hess (hp : Rect P) (W : Matrix d d ℂ) (x y u v : d → ℂ) :
    hp.poly.hess W (dir x y) (dir u v) = dxy x y (dxy u v P) W := by
  rw [Poly.hess_apply, rayHess, (Poly.rayCoeff_of_affine (hp.line W x y)).2,
    (Poly.rayCoeff_of_affine (hp.line W u v)).2, sub_zero, sub_zero]
  exact (Poly.rayCoeff_of_quadratic (a := P W) (b := dxy x y P W + dxy u v P W) (fun z => by
    rw [smul_add, ← add_assoc, hp.two_lines]
    ring)).2

variable (hp : Rect P) (x y u v : d → ℂ)

include hp

theorem dxy_add_left : dxy (x + u) y P = dxy x y P + dxy u y P := by
  ext W
  simp only [Pi.add_apply, ← hp.diff, dir_add_left, map_add]

theorem dxy_add_right : dxy x (y + v) P = dxy x y P + dxy x v P := by
  ext W
  simp only [Pi.add_apply, ← hp.diff, dir_add_right, map_add]

theorem dxy_smul_left (c : ℂ) : dxy (c • x) y P = c • dxy x y P := by
  ext W
  simp only [Pi.smul_apply, ← hp.diff, dir_smul_left, map_smul]

theorem dxy_smul_right (c : ℂ) : dxy x (c • y) P = conj c • dxy x y P := by
  ext W
  simp only [Pi.smul_apply, ← hp.diff, dir_smul_right, map_smul]

theorem dxy_repeat_left : dxy x y (dxy x v P) = 0 := by
  ext W
  have := congrFun (hp.dxy_add_right x y v) W
  simp only [Pi.add_apply, dxy, dir_add_right, ← add_assoc] at this
  simp only [dxy, Pi.zero_apply]
  linear_combination this

theorem dxy_repeat_right : dxy x y (dxy u y P) = 0 := by
  ext W
  have := congrFun (hp.dxy_add_left x y u) W
  simp only [Pi.add_apply, dxy, dir_add_left, ← add_assoc] at this
  simp only [dxy, Pi.zero_apply]
  linear_combination this

theorem dxy_swap_left :
    dxy x y (dxy u v P) = -dxy u y (dxy x v P) := by
  apply eq_neg_of_add_eq_zero_left
  have h := hp.dxy_repeat_left (x + u) y v
  rw [(hp.deriv ..).dxy_add_left, hp.dxy_add_left, dxy_add, dxy_add,
    hp.dxy_repeat_left, hp.dxy_repeat_left, zero_add, add_zero] at h
  exact h

theorem dxy_swap_right :
    dxy x y (dxy u v P) = -dxy x v (dxy u y P) := by
  rw [hp.dxy_swap_left, dxy_comm]

end Rect

/-- Reality condition (compatibility with passing to conjugates). -/
def RealPoly (P : Matrix d d ℂ → ℂ) : Prop :=
  ∀ W, P (star W) = conj (P W)

theorem dxy_conj {P Q : Matrix d d ℂ → ℂ}
    (h : ∀ W, P (star W) = conj (Q W)) (x y : d → ℂ) (W : Matrix d d ℂ) :
    dxy x y P (star W) = conj (dxy y x Q W) := by
  rw [dxy, dxy, map_sub, ← h, ← h, star_add, star_dir]

theorem RealPoly.deriv {P : Matrix d d ℂ → ℂ}
    (h : RealPoly P) (x : d → ℂ) : RealPoly (dxy x x P) := dxy_conj h x x

theorem RealPoly.conj_dxy {P : Matrix d d ℂ → ℂ} (h : RealPoly P)
    {W : Matrix d d ℂ} (hw : star W = W) (x y : d → ℂ) :
    conj (dxy x y P W) = dxy y x P W := by
  rw [← dxy_conj h, hw]

end OAI.NumberTheory.Langlands.ED
