module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.PBun.RFBundles
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferBundle
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferMask
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Embedding into a trivial bundle

Use a block of rows for each window, expressing components in
that chart's frame and weighting by its window function. As we
leave the buffer region, rotate into an extra block.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.PBun

set_option autoImplicit false

noncomputable section
section
open SmoothBranching SmoothBranching.Extensions
open scoped Extensions.Matrix

open SmoothBranching.Micro Pack
open scoped Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I]

private def taper (Y : Mfd 3) [Pack Y] : PM Y := pad Y 0.7 0.9

private lemma mask (Y : Mfd 3) [Pack Y] : PMask 0.9 (taper Y) :=
  pmask_pad Y (by norm_num) (by norm_num)

variable (F : PBun Y I)

private def weighted (i k : Disk Y) (x : V 3) : Matrix I I ℝ :=
  pcut Y k (move i k x) • (F.mat i k x)ᵀ

private def angle (Y : Mfd 3) [Pack Y] (x : V 3) : ℝ :=
  Real.pi / 2 * joined (taper Y) x

private def block [DecidableEq I] (x : V 3) : Option (Disk Y) → Matrix I I ℝ
  | none => Real.cos (angle Y x) • 1
  | some k => ∑ i, Real.sin (Real.pi / 2 * taper Y i x) • weighted F i k x

variable {i j : Disk Y} {x : V 3}

private lemma small : (0.9 : ℝ) ≤ 1 := by norm_num

private lemma weighted_cross (h : Overlap i j 0.9 x) (k : Disk Y) :
    weighted F j k (move i j x) = weighted F i k x * F.mat i j x := by
  classical
  rw [weighted, weighted, Matrix.smul_mul]
  by_cases g : Overlap i k 0.9 x
  · have m : (F.mat i k x)ᵀ * F.mat i j x = (F.mat j k (move i j x))ᵀ := by
      rw [← F.mat_chain h g, Matrix.transpose_mul, Matrix.mul_assoc,
        mul_eq_one_comm.mp (F.mat_orth h), Matrix.mul_one]
    rw [h.comp g small, m]
  · have c := (pmask_pcut Y).mono (by norm_num : (0.5:ℝ) ≤ 0.9)
    rw [c.eq_zero (fun hk => g (h.trans ⟨h.2, hk⟩ small)),
      c.eq_zero (fun hk => g ⟨h.1, hk⟩), zero_smul, zero_smul]

variable [dec : DecidableEq I]

private lemma block_some (hx : x ∈ orbit i 0.9) (k) :
    block F x (some k) = Real.sin (angle Y x) • weighted F i k x := by
  rw [block, angle, (mask Y).joined_eq small (orbit_mono small hx)]
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro j _ h
  rw [(mask Y).eq_zero (fun hj => h (orbit_unique_of_le small small hj hx)),
    mul_zero, Real.sin_zero, zero_smul]

private lemma block_cross (h : Overlap i j 0.7 x) (k) :
    block F (move i j x) k = block F x k * F.mat i j x := by
  have lt : (0.7 : ℝ) < 0.9 := by norm_num
  have g := h.mono lt.le
  have a {x'} {j' : Disk Y} (hx : x' ∈ orbit j' 0.7) : angle Y x' = Real.pi / 2 := by
    rw [angle, taper, joined_pad_eq lt small hx, mul_one]
  cases k with
  | none =>
    rw [block, block, a h.1, a h.2, Real.cos_pi_div_two, zero_smul, Matrix.zero_mul]
  | some k =>
    rw [block_some F g.1, block_some F g.2, a h.1, a h.2,
      weighted_cross F g, Matrix.smul_mul]

private lemma weighted_square (hx : x ∈ orbit i 0.9) (k) :
    (weighted F i k x)ᵀ * weighted F i k x = (pcut Y k (move i k x)) ^ 2 • 1 := by
  rw [weighted, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← sq]
  by_cases hz : pcut Y k (move i k x) = 0
  · simp [hz]
  · rw [F.mat_orth ⟨hx, orbit_mono (by norm_num) ((pmask_pcut Y).mem hz)⟩]

private lemma blocks_square (x) : ∑ o, (block F x o)ᵀ * block F x o = 1 := by
  rw [Fintype.sum_option, block, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_mul, Matrix.one_mul, smul_smul, ← sq]
  by_cases g : ∃ i : Disk Y, x ∈ orbit i 0.9
  · obtain ⟨i,hi⟩ := g
    simp only [block_some F hi, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      weighted_square F hi]
    rw [← Finset.smul_sum, ← Finset.smul_sum, ← Finset.sum_smul,
      pcut_square (orbit_mono small hi), one_smul, smul_smul, ← sq,
      ← add_smul, Real.cos_sq_add_sin_sq, one_smul]
  · have z i := (mask Y).eq_zero (x := x) (fun hi => g ⟨i,hi⟩)
    simp [block, angle, joined, z]

private lemma block_cd (o) : ContDiff ℝ ∞ (fun x => block F x o) := by
  cases o with
  | none => exact (contDiff_const.mul (mask Y).joined_cd).cos.smul contDiff_const
  | some k =>
    simp only [block]
    exact ContDiff.sum fun i _ =>
      (contDiff_const.mul ((mask Y).cd i)).sin.smul
        ((((pmask_pcut Y).cd k).comp (move_cd i k)).smul (F.cd i k).matrix_transpose)

private lemma block_per (x) (n) (o) : block F (x + grid n) o = block F x o := by
  cases o with
  | none => rw [block, block, angle, (mask Y).joined_per]; rfl
  | some k =>
    simp only [block, weighted, move_grid]
    exact Finset.sum_congr rfl fun i _ => by rw [(mask Y).per, (pmask_pcut Y).per, F.per]

private def matrix (x : V 3) : Matrix (Rows Y I) I ℝ :=
  Matrix.of fun i j => block F x i.1 i.2 j

private lemma matrix_iso (x) : (matrix F x)ᵀ * matrix F x = 1 := by
  rw [← blocks_square F x]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rfl

private lemma matrix_spec : F.Embed (matrix F) where
  cd := contDiff_matrix.mpr fun i => contDiff_matrix.mp (block_cd F i.1) i.2
  per x n := Matrix.ext fun i j => congrArg (fun m => m i.2 j) (block_per F x n i.1)
  iso := by
    intro d x
    have e : d = dec := Subsingleton.elim _ _
    subst d
    exact matrix_iso F x
  cross h := Matrix.ext fun i j => congrArg (fun m => m i.2 j) (block_cross F h i.1)

public theorem makeEmbedAPI : EmbedAPI where
  embed_spec F := by
    classical
    exact Classical.epsilon_spec (⟨_, matrix_spec F⟩ : ∃ A, F.Embed A)

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.PBun.makeEmbedAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.PBun
