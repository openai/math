module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.ShakeModel
public import OAI.NumberTheory.Langlands.LMS.Far
public import OAI.NumberTheory.Langlands.LMSRegular

/-! # A model for the directions at infinity -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands

open _root_.Filter _root_.Topology

variable {C : Ac.{0}} [Tensor C] [Rows C]
  {A B : Row C} (M : LMS C)

structure Horizon where
  D : Ac.{0}
  [tensor : Tensor D]
  [abel : Abel D]
  [measured : Measured D]
  [tensorMeasured : TensorMeasured D]
  [complete : LengthComplete D]
  F : TFun C D
  len_eq (A : Row C) : len D (F.obj A.obj) = A.dim
  read : M.far.Embedding (F.flags len_eq)

class HasHorizons : Prop where
  exists_horizon {C : Ac.{0}} [Tensor C] [Rows C] [Rows.Regular C] (M : LMS C) [M.Pure] :
    Nonempty (Horizon M)

namespace Horizon

attribute [instance] tensor abel measured tensorMeasured complete

variable {M} (H : Horizon M)

lemma rank_of_shake (h : A.Same B) (f : Mor A.obj B.obj) (r : ℝ)
    (hr : ∀ t, 0 < t → shake M h f t = r * t) :
    (len H.D).rk (H.F.map f) = r := by
  rw [← shake_model H.read h f]
  let x := M.sumEnd h (shift 0 1) 0
  let y := M.actEnd (.shear h f) x
  have hx (t : ℝ) (ht : 0 ≤ t) : x.ray 0 t = split M h t := by
    unfold x split
    rw [M.sumEnd_ray_zero, Tits.shift_ray _ _ _ ht, mul_one]
    simp
  change h.sum.dim * gap x y = r
  have hz := ((x.tracks_ray 0).tendsto_gap (y.tracks_ray 0)).const_mul h.sum.dim
  refine tendsto_nhds_unique hz (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  unfold y
  rw [M.actEnd_ray_zero, hx t ht.le, ← mul_div_assoc, ← shake, hr t ht,
    mul_div_cancel_right₀ _ ht.ne']

def score (x : Tits (M A)) : Score2 (Sb (H.F.obj A.obj)) :=
  H.F.toFlag H.len_eq A (H.read x)

lemma score_zero (A : Row C) : H.score (A := A) 0 = 0 := by
  change H.F.toFlag _ _ (H.read (0 : M.far A)) = 0
  rw [H.read.map_zero, TFun.toFlag_zero]

lemma dist_score (x y : Tits (M A)) :
    dist (H.score x) (H.score y) ^ 2 = A.dim * dist x y ^ 2 := by
  unfold score
  erw [TFun.dist_toFlag_sq, H.read.dist_map]
  rfl

lemma gap_score (x y : Tits (M A)) :
    gap (H.score x) (H.score y) = A.dim * gap x y := by
  change _ = A.dim * gap (α := M.far A) x y
  erw [← H.read.gap_map, gap, gap]
  unfold score
  rw [← (H.F.toFlag H.len_eq A).map_inf, mul_sub]
  exact congrArg₂ (· - ·) (H.F.mean_toFlag _ _) (H.F.mean_toFlag _ _)

lemma score_shift (x : Tits (M A)) (t : ℝ) :
    H.score (shift x t) = shift (H.score x) t := by
  change H.F.toFlag _ _ (H.read (shift (show M.far A from x) t)) = _
  rw [H.read.map_shift, TFun.toFlag_shift]
  rfl

lemma score_act (e : A.Iso B) (x : Tits (M A)) :
    (H.score (M.actEnd e x)).toScore =
    (H.F.iso e.toIsoA).score (H.score x).toScore := by
  change (H.F.toFlag _ _ (H.read (M.far.act e x))).toScore = _
  erw [H.read.map_act, TFun.toFlag_act]
  rfl

lemma score_mul (x : Tits (M A)) (y : Tits (M B)) :
    (H.score (M.mulEnd x y)).toScore =
    (H.F.mul _ _).score ((H.score x).toScore.tensor (H.score y).toScore) := by
  change (H.F.toFlag _ _ (H.read (M.far.mul (A := A) (B := B) x y))).toScore = _
  erw [H.read.map_mul, TFun.toFlag_mul]
  rfl

end Horizon

end OAI.ArithmeticGeometry.Langlands.LAND.Local
