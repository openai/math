/-
Compare Mathlib.CategoryTheory.Preadditive.Comma.
AddCommGroup instance boilerplate.

Copyright (c) 2026 Sophie Morel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sophie Morel
-/
module
public import OAI.NumberTheory.Beal.Klein.Definitions
import Mathlib.Tactic.Ring

/-!
## Elementary identities in 3-space

Part of the finite exclusion of (3,4,7).

Scalar and cross product identities are also in Mathlib, for its
own data types (see `Mathlib.LinearAlgebra.CrossProduct`).
We prove them directly for our raw formulas.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein
set_option autoImplicit false
open scoped Classical

variable {R S : Type}

namespace Vec

@[simp] lemma map_x (f : R → S) (v : Vec R) : (v.map f).x = f v.x := rfl
@[simp] lemma map_y (f : R → S) (v : Vec R) : (v.map f).y = f v.y := rfl
@[simp] lemma map_z (f : R → S) (v : Vec R) : (v.map f).z = f v.z := rfl

@[simp] lemma cast_x [IntCast R] (v : Vec ℤ) : (v.cast : Vec R).x = (v.x : R) := rfl
@[simp] lemma cast_y [IntCast R] (v : Vec ℤ) : (v.cast : Vec R).y = (v.y : R) := rfl
@[simp] lemma cast_z [IntCast R] (v : Vec ℤ) : (v.cast : Vec R).z = (v.z : R) := rfl

@[simp] lemma zero_x [Zero R] : (0 : Vec R).x = 0 := rfl
@[simp] lemma zero_y [Zero R] : (0 : Vec R).y = 0 := rfl
@[simp] lemma zero_z [Zero R] : (0 : Vec R).z = 0 := rfl

@[simp] lemma neg_x [Neg R] (v : Vec R) : (-v).x = -v.x := rfl
@[simp] lemma neg_y [Neg R] (v : Vec R) : (-v).y = -v.y := rfl
@[simp] lemma neg_z [Neg R] (v : Vec R) : (-v).z = -v.z := rfl

@[simp] lemma add_x [Add R] (u v : Vec R) : (u + v).x = u.x + v.x := rfl
@[simp] lemma add_y [Add R] (u v : Vec R) : (u + v).y = u.y + v.y := rfl
@[simp] lemma add_z [Add R] (u v : Vec R) : (u + v).z = u.z + v.z := rfl

@[simp] lemma sub_x [Sub R] (u v : Vec R) : (u - v).x = u.x - v.x := rfl
@[simp] lemma sub_y [Sub R] (u v : Vec R) : (u - v).y = u.y - v.y := rfl
@[simp] lemma sub_z [Sub R] (u v : Vec R) : (u - v).z = u.z - v.z := rfl

@[simp] lemma scale_x [Mul R] (r : R) (v : Vec R) : (v.scale r).x = r * v.x := rfl
@[simp] lemma scale_y [Mul R] (r : R) (v : Vec R) : (v.scale r).y = r * v.y := rfl
@[simp] lemma scale_z [Mul R] (r : R) (v : Vec R) : (v.scale r).z = r * v.z := rfl

@[simp] lemma e1_x [Zero R] [One R] : (e1 : Vec R).x = 1 := rfl
@[simp] lemma e1_y [Zero R] [One R] : (e1 : Vec R).y = 0 := rfl
@[simp] lemma e1_z [Zero R] [One R] : (e1 : Vec R).z = 0 := rfl

@[simp] lemma e2_x [Zero R] [One R] : (e2 : Vec R).x = 0 := rfl
@[simp] lemma e2_y [Zero R] [One R] : (e2 : Vec R).y = 1 := rfl
@[simp] lemma e2_z [Zero R] [One R] : (e2 : Vec R).z = 0 := rfl

@[simp] lemma e3_x [Zero R] [One R] : (e3 : Vec R).x = 0 := rfl
@[simp] lemma e3_y [Zero R] [One R] : (e3 : Vec R).y = 0 := rfl
@[simp] lemma e3_z [Zero R] [One R] : (e3 : Vec R).z = 1 := rfl

instance [AddCommGroup R] : AddCommGroup (Vec R) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

variable [CommRing R]

lemma scale_scale (r s : R) (v : Vec R) : (v.scale s).scale r = v.scale (r * s) := by
  ext <;> simp [mul_assoc]

@[simp] lemma one_scale (v : Vec R) : v.scale 1 = v := by ext <;> simp
@[simp] lemma zero_scale (v : Vec R) : v.scale 0 = 0 := by ext <;> simp
@[simp] lemma scale_zero (r : R) : scale r 0 = 0 := by ext <;> simp

lemma add_scale (r s : R) (v : Vec R) : v.scale (r + s) = v.scale r + v.scale s := by
  ext <;> simp [add_mul]

lemma scale_add (r : R) (u v : Vec R) : (u + v).scale r = u.scale r + v.scale r := by
  ext <;> simp [mul_add]

lemma neg_scale (r : R) (v : Vec R) : v.scale (-r) = -(v.scale r) := by ext <;> simp

lemma dot_comm (u v : Vec R) : u.dot v = v.dot u := by unfold dot; ring

@[simp] lemma zero_dot (w : Vec R) : (0 : Vec R).dot w = 0 := by
  simp [dot]

lemma add_dot (u v w : Vec R) : (u + v).dot w = u.dot w + v.dot w := by
  simp [dot]
  ring

lemma scale_dot (r : R) (u w : Vec R) : (u.scale r).dot w = r * (u.dot w) := by
  simp [dot]
  ring

lemma neg_dot (u w : Vec R) : (-u).dot w = -(u.dot w) := by
  simp [dot]
  ring

@[simp] lemma dot_zero (w : Vec R) : w.dot 0 = 0 := by
  simp [dot]

lemma dot_add (u v w : Vec R) : w.dot (u + v) = w.dot u + w.dot v := by
  simp [dot]
  ring

lemma dot_scale (r : R) (u w : Vec R) : w.dot (u.scale r) = r * (w.dot u) := by
  simp [dot]
  ring

lemma dot_neg (u w : Vec R) : w.dot (-u) = -(w.dot u) := by
  simp [dot]
  ring

@[simp] lemma zero_cross (w : Vec R) : (0 : Vec R).cross w = 0 := by
  ext <;> simp [cross]

lemma add_cross (u v w : Vec R) : (u + v).cross w = u.cross w + v.cross w := by
  ext <;> simp [cross] <;> ring

lemma scale_cross (r : R) (u w : Vec R) : (u.scale r).cross w = (u.cross w).scale r := by
  ext <;> simp [cross] <;> ring

lemma neg_cross (u w : Vec R) : (-u).cross w = -(u.cross w) := by
  ext <;> simp [cross] <;> ring

@[simp] lemma cross_zero (w : Vec R) : w.cross 0 = 0 := by
  ext <;> simp [cross]

lemma cross_add (u v w : Vec R) : w.cross (u + v) = w.cross u + w.cross v := by
  ext <;> simp [cross] <;> ring

lemma cross_scale (r : R) (u w : Vec R) : w.cross (u.scale r) = (w.cross u).scale r := by
  ext <;> simp [cross] <;> ring

lemma cross_neg (u w : Vec R) : w.cross (-u) = -(w.cross u) := by
  ext <;> simp [cross] <;> ring

lemma cross_anticomm (u v : Vec R) : -(u.cross v) = v.cross u := by
  ext <;> simp [cross] <;> ring

@[simp] lemma cross_self (v : Vec R) : v.cross v = 0 := by
  ext <;> simp [cross, mul_comm]

lemma dot_cross_rotate (u v w : Vec R) : u.dot (v.cross w) = v.dot (w.cross u) := by
  simp only [dot, cross]
  ring

@[simp] lemma dot_self_cross (u v : Vec R) : u.dot (u.cross v) = 0 := by
  rw [dot_cross_rotate, dot_cross_rotate, cross_self, dot_zero]

@[simp] lemma dot_cross_self (u v : Vec R) : v.dot (u.cross v) = 0 := by
  rw [dot_cross_rotate, cross_self, dot_zero]

lemma cross_cross (u v w : Vec R) :
    u.cross (v.cross w) = v.scale (u.dot w) - w.scale (u.dot v) := by
  ext <;> simp [dot, cross] <;> ring

lemma sq_scale (r : R) (v : Vec R) : (v.scale r).sq = r^2 * v.sq := by
  unfold sq
  rw [scale_dot, dot_scale]
  ring

lemma sq_cross (u v : Vec R) : (u.cross v).sq = u.sq * v.sq - (u.dot v)^2 := by
  simp only [sq, dot, cross]
  ring

end Vec

namespace Mat

@[simp] lemma map_a (f : R → S) (A : Mat R) : (A.map f).a = A.a.map f := rfl
@[simp] lemma map_b (f : R → S) (A : Mat R) : (A.map f).b = A.b.map f := rfl
@[simp] lemma map_c (f : R → S) (A : Mat R) : (A.map f).c = A.c.map f := rfl

@[simp] lemma cast_a [IntCast R] (A : Mat ℤ) : (A.cast : Mat R).a = A.a.cast := rfl
@[simp] lemma cast_b [IntCast R] (A : Mat ℤ) : (A.cast : Mat R).b = A.b.cast := rfl
@[simp] lemma cast_c [IntCast R] (A : Mat ℤ) : (A.cast : Mat R).c = A.c.cast := rfl

@[simp] lemma one_a [Zero R] [One R] : (1 : Mat R).a = .e1 := rfl
@[simp] lemma one_b [Zero R] [One R] : (1 : Mat R).b = .e2 := rfl
@[simp] lemma one_c [Zero R] [One R] : (1 : Mat R).c = .e3 := rfl

@[simp] lemma add_a [Add R] (A B : Mat R) : (A + B).a = A.a + B.a := rfl
@[simp] lemma add_b [Add R] (A B : Mat R) : (A + B).b = A.b + B.b := rfl
@[simp] lemma add_c [Add R] (A B : Mat R) : (A + B).c = A.c + B.c := rfl

@[simp] lemma mul_a [Add R] [Mul R] (A B : Mat R) : (A * B).a = A.mulVec B.a := rfl
@[simp] lemma mul_b [Add R] [Mul R] (A B : Mat R) : (A * B).b = A.mulVec B.b := rfl
@[simp] lemma mul_c [Add R] [Mul R] (A B : Mat R) : (A * B).c = A.mulVec B.c := rfl

@[simp] lemma scale_a [Mul R] (r : R) (A : Mat R) : (A.scale r).a = A.a.scale r := rfl
@[simp] lemma scale_b [Mul R] (r : R) (A : Mat R) : (A.scale r).b = A.b.scale r := rfl
@[simp] lemma scale_c [Mul R] (r : R) (A : Mat R) : (A.scale r).c = A.c.scale r := rfl

@[simp] lemma transpose_transpose (A : Mat R) : A.transpose.transpose = A := rfl
lemma transpose_scale [Mul R] (r : R) (A : Mat R) :
    (A.scale r).transpose = A.transpose.scale r := rfl
@[simp] lemma transpose_one [Zero R] [One R] : (1 : Mat R).transpose = 1 := rfl
lemma adj_transpose [CommRing R] (A : Mat R) :
    A.transpose.adj = A.adj.transpose := by
  ext <;> simp [adj, transpose, Vec.cross, mul_comm]

variable [CommRing R]

@[simp] lemma one_mulVec (v : Vec R) : (1 : Mat R).mulVec v = v := by
  ext <;> simp [mulVec]

@[simp] lemma mulVec_zero (A : Mat R) : A.mulVec 0 = 0 := by simp [mulVec]

@[simp] lemma mulVec_e1 (A : Mat R) : A.mulVec .e1 = A.a := by simp [mulVec]
@[simp] lemma mulVec_e2 (A : Mat R) : A.mulVec .e2 = A.b := by simp [mulVec]
@[simp] lemma mulVec_e3 (A : Mat R) : A.mulVec .e3 = A.c := by simp [mulVec]

lemma mulVec_add (A : Mat R) (u v : Vec R) : A.mulVec (u + v) = A.mulVec u + A.mulVec v := by
  ext <;> simp [mulVec] <;> ring

lemma add_mulVec (A B : Mat R) (v : Vec R) : (A + B).mulVec v = A.mulVec v + B.mulVec v := by
  ext <;> simp [mulVec] <;> ring

lemma mulVec_neg (A : Mat R) (v : Vec R) : A.mulVec (-v) = -A.mulVec v := by
  ext <;> simp [mulVec] <;> ring

lemma mulVec_sub (A : Mat R) (u v : Vec R) : A.mulVec (u - v) = A.mulVec u - A.mulVec v := by
  simp only [sub_eq_add_neg, mulVec_add, mulVec_neg]

lemma mulVec_scale (A : Mat R) (r : R) (v : Vec R) :
    A.mulVec (v.scale r) = (A.mulVec v).scale r := by
  ext <;> simp [mulVec] <;> ring

lemma scale_mulVec (A : Mat R) (r : R) (v : Vec R) :
    (A.scale r).mulVec v = (A.mulVec v).scale r := by
  ext <;> simp [mulVec] <;> ring

lemma mulVec_mulVec (A B : Mat R) (v : Vec R) : A.mulVec (B.mulVec v) = (A * B).mulVec v := by
  conv => lhs; rhs; rw [mulVec]
  conv => rhs; rw [mulVec]
  simp only [mulVec_add, mulVec_scale, mul_a, mul_b, mul_c]

instance : Monoid (Mat R) where
  one_mul _ := by ext1 <;> simp
  mul_one _ := by ext1 <;> simp
  mul_assoc _ _ _ := by ext1 <;> simp [mulVec_mulVec]

lemma scale_mul (A B : Mat R) (r : R) : A.scale r * B = (A * B).scale r := by
  ext1 <;> simp [scale_mulVec]

lemma mul_scale (A B : Mat R) (r : R) : A * B.scale r = (A * B).scale r := by
  ext1 <;> simp [mulVec_scale]

@[simp] lemma one_scale (A : Mat R) : A.scale 1 = A := by ext1 <;> simp

lemma scale_scale (r s : R) (A : Mat R) : (A.scale s).scale r = A.scale (r * s) := by
  ext1 <;> simp [Vec.scale_scale]

lemma dot_mulVec (A : Mat R) (u v : Vec R) :
    u.dot (A.mulVec v) = (A.transpose.mulVec u).dot v := by
  simp [Vec.dot, mulVec, transpose]
  ring

lemma transpose_mulVec (A : Mat R) (v : Vec R) :
    A.transpose.mulVec v = ⟨A.a.dot v, A.b.dot v, A.c.dot v⟩ := by
  ext <;> simp [Vec.dot, mulVec, transpose, mul_comm]

lemma transpose_mul (A B : Mat R) :
    (A * B).transpose = B.transpose * A.transpose := by
  ext <;> simp [mulVec, transpose, mul_comm]

@[simp] lemma det_one : det (1 : Mat R) = 1 := by simp [det, Vec.dot, Vec.cross]

@[simp] lemma det_transpose (A : Mat R) : A.transpose.det = A.det := by
  simp only [transpose, det, Vec.dot, Vec.cross]
  ring

lemma det_scale (A : Mat R) (r : R) : (A.scale r).det = r^3 * A.det := by
  simp [det, Vec.scale_dot, Vec.dot_scale, Vec.scale_cross, Vec.cross_scale]
  ring

lemma adj_scale (A : Mat R) (r : R) : (A.scale r).adj = A.adj.scale (r^2) := by
  simp [adj, Vec.scale_cross, Vec.cross_scale, Vec.scale_scale, pow_two, ← transpose_scale]
  rfl

lemma adj_mul_self (A : Mat R) : A.adj * A = scale A.det 1 := by
  have h₁ := Vec.dot_cross_rotate A.a A.b A.c
  have h₂ := Vec.dot_cross_rotate A.c A.a A.b
  ext <;> simp [adj, det, transpose_mulVec, Vec.dot_comm (Vec.cross _ _), ← h₁, h₂]

lemma mul_adj_self (A : Mat R) : A * A.adj = scale A.det 1 := by
  simpa only [adj_transpose, transpose_mul, transpose_transpose, det_transpose,
    transpose_scale, transpose_one] using congrArg transpose (adj_mul_self A.transpose)

set_option maxHeartbeats 600000 in
lemma mulVec_cross (A : Mat R) (u v : Vec R) :
    (A.mulVec u).cross (A.mulVec v) = A.adj.transpose.mulVec (u.cross v) := by
  ext <;> simp [adj, mulVec, Vec.cross] <;> ring

lemma adj_mul (A B : Mat R) : (A * B).adj = B.adj * A.adj := by
  apply Function.LeftInverse.injective transpose_transpose
  rw [transpose_mul, adj, transpose_transpose]
  conv => rhs; rhs; rw [adj, transpose_transpose]
  ext1 <;> simp [mulVec_cross]

lemma det_mul (A B : Mat R) : (A * B).det = A.det * B.det := by
  rw [det, mul_a, mul_b, mul_c, mulVec_cross, dot_mulVec, transpose_transpose, mulVec_mulVec,
    adj_mul_self, scale_mulVec, one_mulVec, Vec.scale_dot]
  rfl

end Mat

end OAI.NumberTheory.Beal.Klein
