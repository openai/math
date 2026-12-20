module
public import OAI.NumberTheory.BSD.AG.Rel.Linear
public import OAI.NumberTheory.BSD.AG.Rel.Forms
import Mathlib.Tactic.Abel

/-!
# Bilinearity

Lemmas about θ and the Poincaré expressions, using the cube identity.
These are stated as equalities in the Picard group, from which one can
extract isomorphisms with `Pic.cl_eq`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}

open Pic (cl)
open scoped Matrix

theorem θ_add (x y : Map X M) : θ (x+y) = θ x + θ y + P x y := by
  rw [P]; abel

theorem cl_θ_add (x y : Map X M) :
    cl (θ (x+y)) = cl (θ x) + cl (θ y) + cl (P x y) := by
  rw [θ_add,map_add,map_add]

variable [Curve.CubeAPI]

theorem cl_θ_neg (x : Map X M) :
    cl (θ (-x)) = cl (θ x) := Pic.cl_eq.mpr (Curve.CubeAPI.even x.raw)

theorem cl_P_add_left (x y z : Map X M) :
    cl (P (x+y) z) = cl (P x z) + cl (P y z) := by
  have h : cl (θ (x+y+z) + θ x + θ y + θ z) =
      cl (θ (x+y) + θ (x+z) + θ (y+z)) :=
    Pic.cl_eq.mpr (Curve.CubeAPI.cube x.raw y.raw z.raw)
  simp only [map_add] at h
  simp only [P,map_sub]
  rw [eq_sub_of_add_eq (eq_sub_of_add_eq (eq_sub_of_add_eq h))]
  abel

theorem cl_P_add_right (x y z : Map X M) :
    cl (P x (y+z)) = cl (P x y) + cl (P x z) := by
  rw [P_comm,cl_P_add_left,P_comm y,P_comm z]

def P_bilin : Map X M →+ Map X M →+ Pic X.sp where
  toFun x :=
    { toFun := fun y => cl (P x y)
      map_zero' := by simp
      map_add' := cl_P_add_right x }
  map_zero' := AddMonoidHom.ext fun y => show cl (P 0 y) = 0 by simp
  map_add' x y := AddMonoidHom.ext (cl_P_add_left x y)

@[simp] theorem P_bilin_apply (x y : Map X M) : P_bilin x y = cl (P x y) := rfl

theorem cl_P_neg_left (x y : Map X M) :
    cl (P (-x) y) = -cl (P x y) := map_neg (P_bilin.flip y) _

theorem cl_P_sub_left (x z y : Map X M) :
    cl (P (x - z) y) = cl (P x y) - cl (P z y) :=
  map_sub (P_bilin.flip y) _ _

theorem cl_P_zsmul_left (n : ℤ) (x y : Map X M) :
    cl (P (n • x) y) = n • cl (P x y) := map_zsmul (P_bilin.flip y) _ _

theorem cl_P_nsmul_left (n : ℕ) (x y : Map X M) :
    cl (P (n • x) y) = n • cl (P x y) := map_nsmul (P_bilin.flip y) _ _

theorem cl_P_sum_left {J : Type*} (s : Finset J) (x : J → Map X M) (y : Map X M) :
    cl (P (∑ i ∈ s, x i) y) = ∑ i ∈ s, cl (P (x i) y) := map_sum (P_bilin.flip y) _ _

theorem cl_P_neg_right (y x : Map X M) :
    cl (P y (-x)) = -cl (P y x) := map_neg (P_bilin y) _

theorem cl_P_sub_right (y x z : Map X M) :
    cl (P y (x - z)) = cl (P y x) - cl (P y z) :=
  map_sub (P_bilin y) _ _

theorem cl_P_zsmul_right (n : ℤ) (y x : Map X M) :
    cl (P y (n • x)) = n • cl (P y x) := map_zsmul (P_bilin y) _ _

theorem cl_P_nsmul_right (n : ℕ) (y x : Map X M) :
    cl (P y (n • x)) = n • cl (P y x) := map_nsmul (P_bilin y) _ _

theorem cl_P_sum_right {J : Type*} (s : Finset J) (x : J → Map X M) (y : Map X M) :
    cl (P y (∑ i ∈ s, x i)) = ∑ i ∈ s, cl (P y (x i)) := map_sum (P_bilin y) _ _

theorem cl_P_self (x : Map X M) :
    cl (P x x) = cl (θ x) + cl (θ x) := by
  apply neg_injective
  rw [← cl_P_neg_right, P, add_neg_cancel, θ_zero, map_sub,map_sub,map_zero, cl_θ_neg]
  abel

theorem cl_θ_nsmul (n : ℕ) (x : Map X M) :
    cl (θ (n • x)) = n^2 • cl (θ x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,cl_θ_add,ih,cl_P_nsmul_left,cl_P_self,add_sq]
    simp only [two_mul,mul_one,one_pow,add_smul,one_smul,smul_add]
    abel

theorem cl_θ_zsmul (n : ℤ) (x : Map X M) :
    cl (θ (n • x)) = n^2 • cl (θ x) := by
  cases n with
  | ofNat n =>
    change cl (θ ((n : ℤ) • x)) = (n : ℤ)^2 • cl (θ x)
    rw [← Nat.cast_pow, natCast_zsmul,natCast_zsmul, cl_θ_nsmul]
  | negSucc n =>
    rw [show Int.negSucc n = -(n.succ : ℤ) from rfl, neg_smul, cl_θ_neg, neg_sq]
    rw [← Nat.cast_pow, natCast_zsmul,natCast_zsmul, cl_θ_nsmul]

variable {ι κ : Type} [Fintype ι]

theorem cl_pair_add_left (x y z : Map X (pow ι)) :
    cl (pair (x+y) z) = cl (pair x z) + cl (pair y z) := by
  simp only [pair,map_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(Map.Additive.proj i).comp_add, cl_P_add_left]

theorem cl_pair_add_right (x y z : Map X (pow ι)) :
    cl (pair x (y+z)) = cl (pair x y) + cl (pair x z) := by
  rw [pair_comm,cl_pair_add_left,pair_comm y,pair_comm z]

def pair_bilin : Map X (pow ι) →+ Map X (pow ι) →+ Pic X.sp where
  toFun x :=
    { toFun := fun y => cl (pair x y)
      map_zero' := by simp
      map_add' := cl_pair_add_right x }
  map_zero' := AddMonoidHom.ext fun y => show cl (pair 0 y) = 0 by simp
  map_add' x y := AddMonoidHom.ext (cl_pair_add_left x y)

@[simp] theorem pair_bilin_apply (x y : Map X (pow ι)) : pair_bilin x y = cl (pair x y) := rfl

theorem cl_pair_neg_left (x y : Map X (pow ι)) :
    cl (pair (-x) y) = -cl (pair x y) := map_neg (pair_bilin.flip y) _

theorem cl_pair_sub_left (x z y : Map X (pow ι)) :
    cl (pair (x - z) y) = cl (pair x y) - cl (pair z y) :=
  map_sub (pair_bilin.flip y) _ _

theorem cl_pair_zsmul_left (n : ℤ) (x y : Map X (pow ι)) :
    cl (pair (n • x) y) = n • cl (pair x y) := map_zsmul (pair_bilin.flip y) _ _

theorem cl_pair_nsmul_left (n : ℕ) (x y : Map X (pow ι)) :
    cl (pair (n • x) y) = n • cl (pair x y) := map_nsmul (pair_bilin.flip y) _ _

theorem cl_pair_sum_left {J : Type*} (s : Finset J) (x : J → Map X (pow ι)) (y : Map X (pow ι)) :
    cl (pair (∑ i ∈ s, x i) y) = ∑ i ∈ s, cl (pair (x i) y) := map_sum (pair_bilin.flip y) _ _

theorem cl_pair_neg_right (y x : Map X (pow ι)) :
    cl (pair y (-x)) = -cl (pair y x) := map_neg (pair_bilin y) _

theorem cl_pair_sub_right (y x z : Map X (pow ι)) :
    cl (pair y (x - z)) = cl (pair y x) - cl (pair y z) :=
  map_sub (pair_bilin y) _ _

theorem cl_pair_zsmul_right (n : ℤ) (y x : Map X (pow ι)) :
    cl (pair y (n • x)) = n • cl (pair y x) := map_zsmul (pair_bilin y) _ _

theorem cl_pair_nsmul_right (n : ℕ) (y x : Map X (pow ι)) :
    cl (pair y (n • x)) = n • cl (pair y x) := map_nsmul (pair_bilin y) _ _

theorem cl_pair_sum_right {J : Type*} (s : Finset J) (x : J → Map X (pow ι)) (y : Map X (pow ι)) :
    cl (pair y (∑ i ∈ s, x i)) = ∑ i ∈ s, cl (pair y (x i)) := map_sum (pair_bilin y) _ _

theorem cl_pair_ray_left (v : ι → ℤ) (x : Map X M) (y : Map X (pow ι)) :
    cl (pair ((Map.ray v).comp x) y) = cl (P x ((Map.row v).comp y)) := by
  rw [pair,map_sum, Map.row_comp, cl_P_sum_right]
  simp only [← Map.comp_assoc, Map.proj_ray,Map.zsmul_comp,Map.id_comp,
    cl_P_zsmul_left,cl_P_zsmul_right]

theorem cl_pair_ray_right (x : Map X (pow ι)) (v : ι → ℤ) (y : Map X M) :
    cl (pair x ((Map.ray v).comp y)) = cl (P ((Map.row v).comp x) y) := by
  rw [pair_comm, cl_pair_ray_left,P_comm]

theorem cl_pair_lin_right_expansion [Fintype κ] (x : Map X (pow κ))
    (A : Matrix κ ι ℤ) (y : Map X (pow ι)) :
    cl (pair x ((Map.lin A).comp y)) =
    ∑ i, ∑ j, A i j • cl (P ((Map.proj i).comp x) ((Map.proj j).comp y)) := by
  simp only [pair,map_sum,← Map.comp_assoc,Map.proj_lin,Map.row_comp,
    cl_P_sum_right,cl_P_zsmul_right]

theorem cl_pair_lin_left [Fintype κ] (A : Matrix κ ι ℤ)
    (x : Map X (pow ι)) (y : Map X (pow κ)) :
    cl (pair ((Map.lin A).comp x) y) =
    cl (pair x ((Map.lin Aᵀ).comp y)) := by
  rw [pair_comm, cl_pair_lin_right_expansion, cl_pair_lin_right_expansion, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Matrix.transpose_apply,P_comm]

theorem cl_pair_lin_right [Fintype κ] (x : Map X (pow κ))
    (A : Matrix κ ι ℤ) (y : Map X (pow ι)) :
    cl (pair x ((Map.lin A).comp y)) =
    cl (pair ((Map.lin Aᵀ).comp x) y) := by
  rw [cl_pair_lin_left, Matrix.transpose_transpose]

end OAI.NumberTheory.BSD.C11.AuxGeom
