module

public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Shell
public import OAI.NumberTheory.BSD.RADCOM.HMat.Cross

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Eul

variable (x y z : QRow ℕ)

@[simp] lemma ux_zero : ux 0 = 0 := by simp [ux]

@[simp] lemma ux_neg : ux (-x) = ux x := by simp [ux]

lemma ux_smul (r : ℝ) : ux (r • x) = r^2 • ux x := by
  unfold ux
  rw [QMat.sq_smul, map_smul]

lemma bra_eq_neg_d_cross : bra x y = -d (x.cross y) := by
  unfold bra ux
  rw [QMat.sq_sub, map_sub, map_add]
  abel

lemma ux_add : ux (x+y) = ux x + ux y - bra x y := by
  rw [bra_eq_neg_d_cross]
  unfold ux
  rw [QMat.sq_add, map_add, map_add, sub_neg_eq_add]

lemma ux_sub : ux (x-y) = ux x + ux y + bra x y := by
  unfold bra; abel

lemma bra_comm : bra x y = bra y x := by
  rw [bra_eq_neg_d_cross, QMat.cross_comm, ← bra_eq_neg_d_cross]

lemma br_comm (i j) : br i j = br j i := bra_comm ..

lemma bra_self : bra x x = -(2 * ux x) := by
  rw [bra, sub_self, ux_zero, two_mul]
  abel

/-- Fixing the left argument. -/
def braLinear : QRow ℕ →ₗ[ℝ] DiffOp (HMat ℕ) where
  toFun := bra x
  map_add' := by
    intro y z
    rw [bra_eq_neg_d_cross, bra_eq_neg_d_cross, bra_eq_neg_d_cross,
      QMat.cross_add, map_add, neg_add]
  map_smul' := by
    intro r y
    rw [bra_eq_neg_d_cross, bra_eq_neg_d_cross, QMat.cross_smul, map_smul, smul_neg]
    rfl

@[simp] lemma braLinear_apply : braLinear x y = bra x y := rfl

@[simp] lemma bra_zero_left : bra 0 x = 0 := by simp [bra]

@[simp] lemma bra_zero_right : bra x 0 = 0 := by simp [bra]

@[simp] lemma bra_neg_right : bra x (-y) = -bra x y := map_neg (braLinear x) y

@[simp] lemma bra_neg_left : bra (-x) y = -bra x y := by
  rw [bra_comm, bra_neg_right, bra_comm]

lemma bra_add_right : bra x (y + z) = bra x y + bra x z := map_add (braLinear x) y z

lemma bra_add_left : bra (x + y) z = bra x z + bra y z := by
  rw [bra_comm, bra_add_right, bra_comm z x, bra_comm z y]

lemma bra_sub_right : bra x (y - z) = bra x y - bra x z := map_sub (braLinear x) y z

lemma bra_sub_left : bra (x - y) z = bra x z - bra y z := by
  rw [bra_comm, bra_sub_right, bra_comm z x, bra_comm z y]

lemma bra_smul_right (r : ℝ) : bra x (r • y) = r • bra x y := map_smul (braLinear x) r y

lemma bra_smul_left (r : ℝ) : bra (r • x) y = r • bra x y := by
  rw [bra_comm, bra_smul_right, bra_comm]

lemma ux_rat_smul (r : ℚ) : ux (r • x) = (r:ℝ)^2 • ux x := by
  rw [← Rat.cast_smul_eq_qsmul ℝ, ux_smul]

lemma bra_rat_smul_right (r : ℚ) : bra x (r • y) = (r:ℝ) • bra x y := by
  rw [← Rat.cast_smul_eq_qsmul ℝ, bra_smul_right]

lemma bra_rat_smul_left (r : ℚ) : bra (r • x) y = (r:ℝ) • bra x y := by
  rw [← Rat.cast_smul_eq_qsmul ℝ, bra_smul_left]

lemma bra_sum_right {ι : Type*} (s : Finset ι) (f : ι → QRow ℕ) :
    bra x (∑ i ∈ s, f i) = ∑ i ∈ s, bra x (f i) := map_sum (braLinear x) f s

lemma bra_sum_left {ι : Type*} (s : Finset ι) (f : ι → QRow ℕ) :
    bra (∑ i ∈ s, f i) x = ∑ i ∈ s, bra (f i) x := by
  rw [bra_comm, bra_sum_right]; exact Finset.sum_congr rfl fun _ _ => bra_comm ..

open scoped Quaternion

lemma bra_slide (q : ℍ) :
    bra (QMat.scalar q * x) y = bra x (QMat.scalar (star q) * y) := by
  have h : (QMat.scalar q * x).cross y = x.cross (QMat.scalar (star q) * y) := by
    apply HMat.ext
    simp only [HMat.mat_cross, QMat.adj_mul, QMat.adj_scalar, star_star, QMat.mul_assoc]
  rw [bra_eq_neg_d_cross, h, ← bra_eq_neg_d_cross]

variable {x y z} {s : Finset ℕ}

lemma ux_on (hx : x.Cols s) : (ux x).On s := .d hx.sq

lemma bra_on (hx : x.Cols s) (hy : y.Cols s) : (bra x y).On s := by
  rw [bra_eq_neg_d_cross]
  exact .neg (.d (hx.cross hy))

lemma br_on {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) : (br i j).On s :=
  bra_on (QMat.cols_unitRow hi) (QMat.cols_unitRow hj)

namespace Poly.Shell

variable {p : Poly (HMat ℕ)} {c : Color} (hp : p.Shell s)
include hp

lemma ux_sq (hx : x.TintRay c) : ux x ^ 2 • p = 0 := (hp.along hx).sq

omit hp in
private lemma kill_of_double {A : DiffOp (HMat ℕ)} (h : (A + A) • p = 0) : A • p = 0 := by
  let : IsAddTorsionFree (Poly (HMat ℕ)) := .of_isTorsionFree ℝ _
  refine smul_right_injective _ (by decide : (2:ℕ) ≠ 0) ?_
  simpa only [two_smul, add_zero, add_smul] using h

lemma bra_sq (hx : x.TintRay c) (hy : y.TintRay c) :
    (bra x y ^ 2 + 2 * (ux x * ux y)) • p = 0 := by
  apply kill_of_double
  have alg :
      (bra x y ^ 2 + 2 * (ux x * ux y)) + (bra x y ^ 2 + 2 * (ux x * ux y)) =
      ux (x+y) ^ 2 + ux (x-y) ^ 2 - (ux x ^ 2 + ux y ^ 2) - (ux x ^ 2 + ux y ^ 2) := by
    rw [ux_add, ux_sub]; ring
  rw [alg]
  simp only [add_smul, sub_smul, hp.ux_sq (hx.add hy), hp.ux_sq (hx.sub hy),
    hp.ux_sq hx, hp.ux_sq hy, add_zero, sub_zero]

lemma contract_sub (hx : x.TintRay c) (hy : y.TintRay c) (hz : z.TintRay c) :
    (bra x y * bra y z - ux y * bra x z) • p = 0 := by
  apply kill_of_double
  have alg :
      (bra x y * bra y z - ux y * bra x z) + (bra x y * bra y z - ux y * bra x z) =
      (bra y (x+z) ^ 2 + 2 * (ux y * ux (x+z))) -
      (bra y x ^ 2 + 2 * (ux y * ux x)) -
      (bra y z ^ 2 + 2 * (ux y * ux z)) := by
    rw [ux_add, bra_add_right, bra_comm x y]
    ring
  rw [alg, sub_smul, sub_smul, hp.bra_sq hy (hx.add hz), hp.bra_sq hy hx, hp.bra_sq hy hz,
    sub_zero, sub_zero]

lemma contract (hx : x.TintRay c) (hy : y.TintRay c) (hz : z.TintRay c) :
    (bra x y * bra y z) • p = (ux y * bra x z) • p :=
  sub_eq_zero.mp (by rw [← sub_smul]; exact hp.contract_sub hx hy hz)

lemma endpoint (hx : x.TintRay c) (hy : y.TintRay c) :
    (ux x * bra x y) • p = 0 := by
  let : IsAddTorsionFree (Poly (HMat ℕ)) := .of_isTorsionFree ℝ _
  have h := hp.contract hx hx hy
  rw [bra_self, two_mul, neg_mul, neg_smul, add_mul, add_smul] at h
  refine smul_right_injective _ (by decide : (3:ℕ) ≠ 0) ?_
  dsimp only
  rw [smul_zero, show (3:ℕ) = 2+1 from rfl, add_smul, one_smul, two_smul]
  exact neg_eq_iff_add_eq_zero.mp h

lemma plucker {w : QRow ℕ} (hx : x.TintRay c) (hy : y.TintRay c)
    (hz : z.TintRay c) (hw : w.TintRay c) :
    (bra x y * bra z w + bra x z * bra y w + bra x w * bra y z) • p = 0 := by
  have alg :
      (bra x y * bra z w + bra x z * bra y w + bra x w * bra y z) =
      (bra x (y+z) * bra (y+z) w - ux (y+z) * bra x w) -
      (bra x y * bra y w - ux y * bra x w) -
      (bra x z * bra z w - ux z * bra x w) := by
    rw [bra_add_right, bra_add_left, ux_add]
    ring
  rw [alg, sub_smul, sub_smul, hp.contract_sub hx (hy.add hz) hw,
    hp.contract_sub hx hy hw, hp.contract_sub hx hz hw, sub_zero, sub_zero]

/-- Width evaluation along a square. -/
lemma eval_add_smul_sq (hx : x.TintRay c) (W) (r : ℝ) :
    p (W + r • x.sq) = p W + r * (ux x • p) W :=
  (hp.along hx).eval_add_smul W r

lemma eval_add_rat_smul_sq (hx : x.TintRay c) (W) (r : ℚ) :
    p (W + r • x.sq) = p W + (r:ℝ) * (ux x • p) W := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact hp.eval_add_smul_sq hx _ _

lemma eval_add_sq (hx : x.TintRay c) (W) :
    p (W + x.sq) = p W + (ux x • p) W :=
  (hp.along hx).eval_add W

lemma eval_ux_add (hx : x.TintRay c) (W) (r : ℝ) :
    (ux x • p) (W + r • x.sq) = (ux x • p) W := by
  rw [(hp.op _).eval_add_smul_sq hx, ← mul_smul, ← sq, hp.ux_sq hx]
  simp

lemma eval_endpoint (hx : x.TintRay c) (hy : y.TintRay c) (W) (r : ℝ) :
    (bra x y • p) (W + r • x.sq) = (bra x y • p) W := by
  rw [(hp.op _).eval_add_smul_sq hx, ← mul_smul, hp.endpoint hx hy]
  simp

end Poly.Shell
end OAI.NumberTheory.BSD.RADCOM.Eul
