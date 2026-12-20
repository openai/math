module
public import OAI.NumberTheory.BSD.C11.B.NoiseSmooth
public import OAI.NumberTheory.BSD.C09.Quaternion.Defs
public import OAI.NumberTheory.BSD.C09.Quaternion.Push
import OAI.NumberTheory.BSD.C09.Quaternion.Schur

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C10.Pair

open QHerm Set
open scoped Quaternion Matrix Matrix.Norms.Frobenius

variable {I J : Type} [DecidableEq I]

/-- Full covariance coordinates:
per site i we have two anchors (i,false), (i,true).
The static block (low) and the variable block (high). -/
def low (I : Type) (i : I) := (i, false)
def high (I : Type) (i : I) := (i, true)

/-- Permute to static block then variable block. -/
def order (I : Type) : I × Bool ≃ I ⊕ I where
  toFun | (i,false) => Sum.inl i | (i,true) => Sum.inr i
  invFun := Sum.elim (low I) (high I)
  left_inv | (_,false) | (_,true) => rfl
  right_inv | Sum.inl _ | Sum.inr _ => rfl

def cov (S : QHerm I) : QHerm (I × Bool) :=
  (block ((10:ℝ) • 1) ((2:ℝ) • 1) ((4:ℝ) • S - (2:ℝ) • 1)).submatrix (order I)

def motion (I : Type) : Matrix (I × Bool) I ℍ :=
  (2:ℝ) • qpush (high I)

theorem motion_low (i j : I) : motion I (i,false) j = 0 := by
  simp [motion, qpush_apply, high]

theorem motion_high : (motion I).submatrix (high I) id = (2:ℝ) • 1 := by
  ext i j : 1
  simp [motion, qpush_apply, high, Matrix.one_apply]

@[simp] theorem cov_ll (S : QHerm I) : (cov S).submatrix (low I) = (10:ℝ) • 1 := rfl

@[simp] theorem cov_lr (S : QHerm I) : (cov S).off (low I) (high I) = (2:ℝ) • 1 := rfl

@[simp] theorem cov_rl (S : QHerm I) : (cov S).off (high I) (low I) = (2:ℝ) • 1 := by
  rw [← off_conjTranspose, cov_lr]; simp

@[simp] theorem cov_rr (S : QHerm I) : (cov S).submatrix (high I) = (4:ℝ) • S - (2:ℝ) • 1 := rfl

variable [Fintype I]

theorem cov_add (S Z : QHerm I) : cov (S+Z) = cov S + Z.cong (motion I) := by
  ext ⟨i,b⟩ ⟨j,c⟩ : 2
  cases b <;> cases c <;>
    simp [cov, order, motion, high, qpush_apply, Matrix.mul_apply, apply_ite star]
  module

theorem cov_continuous : Continuous (cov (I := I)) := by
  unfold cov
  fun_prop

/-- A convenient open domain in covariance coordinates. -/
def Room (S : QHerm I) := (S - (2:ℝ) • 1).PD

theorem isOpen_room : IsOpen {S : QHerm I | Room S} :=
  isOpen_pd.preimage (f := fun S => S - (2:ℝ) • 1) (by fun_prop)

variable {S : QHerm I}

theorem Room.one_le (h : Room S) : 1 ≤ S := by
  have h' : (2:ℝ) • 1 ≤ S := sub_nonneg.mp (PD.nonneg h)
  exact le_trans (le_smul_of_one_le_left zero_le_one (by norm_num : (1:ℝ) ≤ 2)) h'

theorem Room.pd (h : Room S) : S.PD := pd_one.mono h.one_le

private theorem one_inv : (1 : QHerm I)⁻¹ = 1 := by
  apply QHerm.ext
  simpa using (pd_one (ι := I)).mul_inv

theorem Room.eval_inv (h : Room S) (x : QCol I) : (S⁻¹).eval x ≤ ‖x‖^2 := by
  have h' : S⁻¹ ≤ (1 : QHerm I)⁻¹ := (inv_le_inv_iff h.pd pd_one).mpr h.one_le
  simpa [one_inv] using QHerm.le_iff.mp h' x

private theorem inv_sm {c : ℝ} (hc : 0 < c) (h : S.PD) :
    (c • S)⁻¹ = c⁻¹ • S⁻¹ := by
  apply QHerm.ext
  apply (h.smul hc).isUnit.mul_left_cancel
  rw [(h.smul hc).mul_inv, smul_m, smul_m, Matrix.smul_mul, Matrix.mul_smul,
    smul_inv_smul₀ hc.ne', h.mul_inv]

theorem Room.margin (h : Room S) : (cov S - (2:ℝ) • 1).PD := by
  unfold cov
  rw [← submatrix_one (order I) (order I).injective, ← submatrix_smul,
    ← submatrix_sub]
  apply PD.submatrix _ (order I).injective
  rw [← block_one, ← block_smul, ← block_sub, smul_zero, sub_zero,
    show (10:ℝ) • (1:QHerm I) - (2:ℝ) • 1 = (8:ℝ) • 1 by module, block_pd_iff_left]
  have h8 : (0:ℝ) < 8 := by norm_num
  refine ⟨pd_one.smul h8, ?_⟩
  rw [inv_sm h8 pd_one, one_inv, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    star_trivial]
  convert ((PD.smul h (show (0:ℝ) < 4 by norm_num)).add
    (pd_one.smul (show (0:ℝ)<7/2 by norm_num))) using 1
  apply QHerm.ext
  simp only [sub_m, add_m, cong_m, smul_m, one_m, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, star_trivial, Matrix.smul_mul, Matrix.one_mul]
  module

section

/-- ShapeAt of a realized set of sites on bigger anchor type J. -/
structure ShapeAt (Y : QHerm J) (l r : I → J) (S : QHerm I) : Prop where
  low : Y.submatrix l = (10:ℝ) • 1
  cross : Y.off l r = (2:ℝ) • 1
  high : Y.submatrix r = (4:ℝ) • S - (2:ℝ) • 1

omit [Fintype I] in
theorem shapeAt_cov {Y : QHerm J} (i : I × Bool → J)
    (h : Y.submatrix i = cov S) :
    ShapeAt Y (i ∘ low I) (i ∘ high I) S := by
  exact ⟨(congrArg (·.submatrix (low I)) h).trans (cov_ll S),
    (congrArg (·.off (low I) (high I)) h).trans (cov_lr S),
    (congrArg (·.submatrix (high I)) h).trans (cov_rr S)⟩

/-- Coupling for a fresh query anchor q at probe x. -/
structure Coupled (Y : QHerm J) (l r : I → J) (q : Unit → J) (x : QCol I) : Prop where
  low : Y.off l q = 0
  high : Y.off r q = (2:ℝ) • x

theorem coupled_motion {Y : QHerm J} (i : I × Bool → J) (q : Unit → J) (x : QCol I)
    (h : Y.off i q = motion I * x) :
    Coupled Y (i ∘ low I) (i ∘ high I) q x := by
  constructor
  · change (Y.off i q).submatrix (low I) id = 0
    rw [h]; ext j u : 1; simp [low, Matrix.mul_apply, motion_low]
  · change (Y.off i q).submatrix (high I) id = _
    rw [h, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, motion_high]
    simp

end

/-- Covariance after omission of permanent groups. -/
def minus (Y : QHerm J) (r : I → J) : QHerm J :=
  Y - ((2:ℝ) • 1 + Y.submatrix r)⁻¹.cong (Y.off id r)

namespace ShapeAt
variable {Y : QHerm J} {l r : I → J}

private theorem shift (h : ShapeAt Y l r S) (hS : S.PD) :
    ((2:ℝ) • 1 + Y.submatrix r)⁻¹ = (4:ℝ)⁻¹ • S⁻¹ := by
  rw [h.high, add_sub_cancel, inv_sm (by norm_num) hS]

private theorem blockMinus (h : ShapeAt Y l r S) (hS : S.PD)
    {A B : Type} (i : A → J) (j : B → J) :
    (minus Y r).off i j = Y.off i j -
      (4:ℝ)⁻¹ • (Y.off i r * (S⁻¹).m * Y.off r j) := by
  rw [off, minus, h.shift hS, sub_m, cong_m, off_conjTranspose, Matrix.submatrix_sub,
    Pi.sub_apply, Pi.sub_apply,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id,
    smul_m, Matrix.mul_smul, Matrix.smul_mul]
  rfl

private theorem diagMinus (h : ShapeAt Y l r S) (hS : S.PD)
    {A : Type} (i : A → J) :
    (minus Y r).submatrix i = Y.submatrix i -
      (4:ℝ)⁻¹ • (S⁻¹).cong ((Y.off r i)ᴴ) := by
  apply QHerm.ext
  rw [sub_m, smul_m, cong_m, Matrix.conjTranspose_conjTranspose, off_conjTranspose]
  exact h.blockMinus hS i i

theorem minus_low (h : ShapeAt Y l r S) (hS : S.PD) :
    (minus Y r).submatrix l = (10:ℝ) • 1 - S⁻¹ := by
  rw [h.diagMinus hS, off_conjTranspose, h.cross, h.low]
  congr 1
  apply QHerm.ext
  rw [smul_m, cong_m, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  module

theorem residual (h : ShapeAt Y l r S) (hS : S.PD) :
    (2:ℝ) • 1 - (minus Y r).submatrix r = S⁻¹ := by
  apply QHerm.ext
  have he : Y.off r r = (4:ℝ) • S.m - (2:ℝ) • 1 := congrArg QHerm.m h.high
  change (2:ℝ) • 1 - (minus Y r).off r r = (S⁻¹).m
  rw [h.blockMinus hS, he, Matrix.sub_mul, Matrix.smul_mul, hS.mul_inv,
    Matrix.smul_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
    hS.inv_mul, Matrix.mul_one]
  module

variable {x : QCol I} {q : Unit → J}

theorem minus_cross (h : ShapeAt Y l r S) (hS : S.PD) (c : Coupled Y l r q x) :
    (minus Y r).off l q = -((S⁻¹).m * x) := by
  rw [h.blockMinus hS, c.low, c.high, h.cross, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  module

theorem minus_diag (h : ShapeAt Y l r S) (hS : S.PD) (c : Coupled Y l r q x) :
    (minus Y r).submatrix q = Y.submatrix q - scalar ((S⁻¹).eval x) := by
  rw [h.diagMinus hS, c.high, ← cong_col]
  congr 1
  apply QHerm.ext
  rw [smul_m, cong_m, cong_m, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, star_trivial,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  module

end ShapeAt

open Noise

def home (θ : I → Θ) : QHerm I :=
  diagonal fun i => 3 + θ i

omit [Fintype I] in
theorem home_diag (θ : I → Θ) :
    home θ = (3:ℝ) • 1 + diagonal (fun i => (θ i : ℝ)) := by
  rw [← diagonal_const, ← diagonal_add]; rfl

theorem point_home (θ : I → Θ) (Z : QHerm I) :
    point (fun i => rankOne (QCol.e i)) ((3:ℝ) • 1 + Z) θ = home θ + Z := by
  rw [home_diag, diagonal_eq_sum]
  exact add_right_comm ..

theorem home_bounds (θ : I → Θ) :
    home θ ∈ Icc ((5/2:ℝ) • 1) ((4:ℝ) • 1) := by
  rw [← diagonal_const, ← diagonal_const]
  refine ⟨diagonal_le (fun i => ?_), diagonal_le (fun i => ?_)⟩ <;>
    dsimp <;> linarith [(θ i).property.1, (θ i).property.2]

theorem room_of_le (h : (5/2:ℝ) • 1 ≤ S) : Room S := by
  apply (pd_one.smul (show (0:ℝ) < 1/2 by norm_num)).mono
  rw [le_sub_iff_add_le, ← add_smul]
  convert h using 2
  norm_num

theorem room_home (θ : I → Θ) : Room (home θ) := room_of_le (home_bounds θ).1

theorem home_continuous : Continuous (home (I := I)) := by unfold home; fun_prop

end OAI.NumberTheory.BSD.C10.Pair
