module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Screen.APIAlgebraScreen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pack
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# Screen reading: algebraic and regularity properties

Provides `Screen.API`, including kernel properties of the metric
screen according to whether the change of metric is conformal or
longitudinal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open CEFE Matrix Filter
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

namespace Proof
open SmoothBranching.Extensions
open scoped PolyFamily RealArith

theorem scrTF_lin (n) : IsLinearMap ℝ (scrTF n) := by poly_fam

theorem tf_lin (e θ) : IsLinearMap ℝ (tf e θ) := by poly_fam

theorem read_lin (e θ) : IsLinearMap ℝ (read e θ) := by poly_fam

def pack : Mat 3 3 ≃ₗ[ℝ] (Fin 3 × Fin 3 → ℝ) := Pack.pi _ (Pack.flat 3)

theorem pack_apply (h i) : pack h i = h i.1 i.2 := rfl

theorem matrix_eq (e θ) : matrix e θ = Pack.matrix Pack.state pack (read e θ) := by
  ext i j
  rw [Pack.matrix_apply, Pack.vector_eq, pack_apply]
  rfl

theorem apply_matrix (e θ v) :
    matrix e θ *ᵥ (fun i => (Pack.state v i : ℂ)) =
      fun i => (read e θ v i.1 i.2 : ℂ) := by
  rw [matrix_eq]
  have h : (fun i => (Pack.state v i : ℂ)) = Pack.enc Pack.state v :=
    funext fun i => (Pack.enc_apply ..).symm
  rw [h, Pack.matrix_mulVec_enc _ _ (read_lin e θ)]
  funext i
  rw [Pack.enc_apply, pack_apply]

theorem eta_vecT (t v) : ESU.eta *ᵥ vecT t v = vecT (-t) v := by
  funext i
  rw [ESU.eta, mulVec_diagonal]
  cases i using Fin.cases
  · rw [vecT_zero, vecT_zero, vecT_zero, neg_one_mul]
  · rw [vecT_succ, vecT_succ, vecT_succ, one_mul]

theorem eta_mul : ESU.eta * ESU.eta = 1 := by
  refine ext_of_mulVec_single fun i => ?_
  rw [one_mulVec, ← vecT_space (Pi.single i (1 : ℝ)), ← mulVec_mulVec, eta_vecT, eta_vecT, neg_neg]

theorem eta_inv : ESU.eta⁻¹ = ESU.eta := inv_eq_right_inv eta_mul

theorem raised_eq (e k) :
    raised e k = e⁻¹ *ᵥ (ESU.eta *ᵥ ((e⁻¹)ᵀ *ᵥ k)) := by
  rw [raised, solderMetric, Matrix.mul_inv_rev, Matrix.mul_inv_rev, eta_inv,
    transpose_nonsing_inv, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

theorem raised_one (θ) : raised 1 (cov θ) = vecT 1 θ := by
  rw [raised_eq, inv_one, transpose_one, one_mulVec, one_mulVec, cov, eta_vecT, neg_neg]

theorem ray_one (θ) : ray 1 θ = vecT 1 θ := by rw [ray, raised_one, one_mulVec]

theorem regular_one (θ) : regular 1 θ := by
  rw [regular, det_one, raised_one, ray_one, vecT_zero]
  exact ⟨one_pos, one_pos, one_pos⟩

theorem tf_one (θ h) : tf 1 θ h = scrTF θ h := by
  rw [tf, inv_one, transpose_one, one_mul, mul_one, dir, ray_one, vecT_zero, inv_one, one_smul,
    space_vecT]

theorem weight_one (q θ) : weight q 1 θ = 2 * S3.z q ^ 2 / bias := by
  rw [weight, weightAt, raised_one, vecT_zero, det_one, mul_one, mul_one]

theorem denominator_pos {e θ} (h : regular e θ) :
    0 < bias * e.det * raised e (cov θ) 0 :=
  mul_pos (mul_pos bias_pos h.1) h.2.1

theorem weight_pos {q e θ} (hz : S3.z q ≠ 0)
    (h : regular e θ) : 0 < weight q e θ :=
  div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hz)) (denominator_pos h)

/-! ## Smoothness -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {e : E → Mat 4 4} {θ : E → V 3}

theorem contDiffAt_raised (he : ContDiffAt ℝ ∞ e x) (he' : (e x).det ≠ 0)
    {k : E → V 4} (hk : ContDiffAt ℝ ∞ k x) :
    ContDiffAt ℝ ∞ (fun y => raised (e y) (k y)) x := by
  simp only [raised_eq]
  have hi := he.matrix_inv he'
  exact hi.matrix_mulVec (contDiffAt_const.matrix_mulVec (hi.matrix_transpose.matrix_mulVec hk))

variable (he : ContDiffAt ℝ ∞ e x) (ht : ContDiffAt ℝ ∞ θ x) (h : regular (e x) (θ x))
include he ht h

theorem raised_cov_smooth : ContDiffAt ℝ ∞ (fun y => raised (e y) (cov (θ y))) x :=
  contDiffAt_raised he h.1.ne' ((show ContDiff ℝ ∞ cov from by poly_fam).contDiffAt.comp x ht)

theorem ray_smooth : ContDiffAt ℝ ∞ (fun y => ray (e y) (θ y)) x :=
  he.matrix_mulVec (raised_cov_smooth he ht h)

theorem dir_smooth : ContDiffAt ℝ ∞ (fun y => dir (e y) (θ y)) x := by
  have hr := ray_smooth he ht h
  have hs : ContDiff ℝ ∞ (space : V 4 → V 3) := by poly_fam
  exact ((contDiffAt_pi.mp hr 0).inv h.2.2.ne').smul (hs.contDiffAt.comp x hr)

theorem contDiffAt_tf {w : E → Mat 4 4} (hw : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (fun y => tf (e y) (θ y) (w y)) x := by
  have hs : ContDiff ℝ ∞ (fun z : V 3 × Mat 4 4 => scrTF z.1 z.2) := by poly_fam
  have hi := he.matrix_inv h.1.ne'
  unfold tf
  have hz := hs.contDiffAt.comp x ((dir_smooth he ht h).prodMk
    ((hi.matrix_transpose.matrix_mul hw).matrix_mul hi))
  simp only [Function.comp_def] at hz
  exact hz

theorem contDiffAt_read {v : E → State} (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => read (e y) (θ y) (v y)) x := by
  have hs : ContDiff ℝ ∞
      (fun z : Mat 4 4 × State => solderVar z.1 (legPart (z.2.grad 0))) := by poly_fam
  unfold read
  have hw := hs.contDiffAt.comp x (he.prodMk hv)
  simp only [Function.comp_def] at hw
  exact contDiffAt_tf he ht h hw

theorem contDiffAt_weight {z : E → ℝ} (hz : ContDiffAt ℝ ∞ z x) :
    ContDiffAt ℝ ∞ (fun y => weightAt (z y) (e y) (θ y)) x := by
  unfold weightAt
  exact (contDiffAt_const.mul (hz.pow 2)).div
    ((contDiffAt_const.mul he.matrix_det).mul (contDiffAt_pi.mp (raised_cov_smooth he ht h) 0))
    (denominator_pos h).ne'

end

theorem regular_open : IsOpen {x : Mat 4 4 × V 3 | regular x.1 x.2} := by
  refine isOpen_iff_mem_nhds.mpr fun x h => ?_
  have he : ContDiffAt ℝ ∞ Prod.fst x := contDiffAt_fst
  exact ((he.matrix_det.continuousAt.eventually (lt_mem_nhds h.1))).and
    (((contDiffAt_pi.mp (raised_cov_smooth he contDiffAt_snd h) 0).continuousAt.eventually
        (lt_mem_nhds h.2.1)).and
      ((contDiffAt_pi.mp (ray_smooth he contDiffAt_snd h) 0).continuousAt.eventually
        (lt_mem_nhds h.2.2)))

theorem tf_smooth {e θ} (h : regular e θ) (w) : ContDiffAt ℝ ∞
    (fun x : Mat 4 4 × V 3 × Mat 4 4 => tf x.1 x.2.1 x.2.2)
    (e, θ, w) :=
  contDiffAt_tf contDiffAt_fst contDiffAt_snd.fst (by dsimp only; exact h) contDiffAt_snd.snd

theorem read_smooth {e θ} (h : regular e θ) (v) : ContDiffAt ℝ ∞
    (fun x : Mat 4 4 × V 3 × State => read x.1 x.2.1 x.2.2)
    (e, θ, v) :=
  contDiffAt_read contDiffAt_fst contDiffAt_snd.fst (by dsimp only; exact h) contDiffAt_snd.snd

theorem matrix_smooth {e θ} (h : regular e θ) : ContDiffAt ℝ ∞
    (fun x : Mat 4 4 × V 3 => matrix x.1 x.2)
    (e, θ) := by
  have hm (i : Fin 3 × Fin 3) (j : Ix.State) :
      ContDiffAt ℝ ∞ (fun x => matrix x.1 x.2 i j) (e, θ) := by
    have hr : ContDiffAt ℝ ∞ (fun x => read x.1 x.2 (Pack.state.symm (Pi.single j 1))) (e, θ) :=
      contDiffAt_read contDiffAt_fst contDiffAt_snd (by dsimp only; exact h) contDiffAt_const
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_matrix.mp hr i.1 i.2)
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hm i)

theorem weightAt_smooth {e θ} (h : regular e θ) (z) : ContDiffAt ℝ ∞
    (fun x : ℝ × Mat 4 4 × V 3 => weightAt x.1 x.2.1 x.2.2)
    (z, e, θ) :=
  contDiffAt_weight contDiffAt_snd.fst contDiffAt_snd.snd (by dsimp only; exact h)
    contDiffAt_fst

/-! ## Screen projection -/

theorem proj_transpose (n) : (scrProj n)ᵀ = scrProj n := by
  rw [scrProj, transpose_sub, transpose_one, transpose_vecMulVec]

theorem proj_axis {n : V 3} (hn : n ⬝ᵥ n = 1) : scrProj n *ᵥ n = 0 := by
  rw [scrProj, sub_mulVec, vecMulVec_mulVec, hn, MulOpposite.op_one, one_smul, one_mulVec,
    sub_self]

theorem proj_mul {n : V 3} (hn : n ⬝ᵥ n = 1) : scrProj n * scrProj n = scrProj n := by
  conv => lhs; rhs; rw [scrProj]
  rw [mul_sub, mul_one, mul_vecMulVec, proj_axis hn, zero_vecMulVec, sub_zero]

theorem proj_trace {n : V 3} (hn : n ⬝ᵥ n = 1) : (scrProj n).trace = 2 := by
  rw [scrProj, trace_sub, trace_one, Fintype.card_fin, trace_vecMulVec, hn]
  norm_num

theorem space_dyad (x y : V 4) :
    (vecMulVec x y).submatrix Fin.succ Fin.succ = vecMulVec (space x) (space y) := rfl

theorem space_eta : ESU.eta.submatrix Fin.succ Fin.succ = 1 := by
  ext i j
  simp only [ESU.eta, submatrix_apply, diagonal_apply, Fin.succ_inj, vecT_succ, one_apply]

theorem scrTF_die_left {n} {x : V 4} (h : scrProj n *ᵥ space x = 0) (y) :
    scrTF n (vecMulVec x y) = 0 := by
  unfold scrTF
  dsimp only
  rw [space_dyad, mul_vecMulVec, h, zero_vecMulVec, zero_mul, trace_zero, zero_div,
    zero_smul, sub_zero]

theorem scrTF_die_right {n} {x : V 4} (h : scrProj n *ᵥ space x = 0) (y) :
    scrTF n (vecMulVec y x) = 0 := by
  unfold scrTF
  dsimp only
  rw [space_dyad, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, proj_transpose, h,
    vecMulVec_zero, trace_zero, zero_div, zero_smul, sub_zero]

theorem scrTF_eta {n : V 3} (hn : n ⬝ᵥ n = 1) : scrTF n ESU.eta = 0 := by
  unfold scrTF
  dsimp only
  rw [space_eta, mul_one, proj_mul hn, proj_trace hn, div_self (by norm_num : (2 : ℝ) ≠ 0),
    one_smul, sub_self]

theorem ray_eq {e θ} (h : regular e θ) :
    ray e θ = ESU.eta *ᵥ ((e⁻¹)ᵀ *ᵥ cov θ) := by
  rw [ray, raised_eq, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.1.ne'),
    one_mulVec]

theorem space_ray {e θ} (h : regular e θ) :
    space (ray e θ) = ray e θ 0 • dir e θ := by
  rw [dir, smul_smul, mul_inv_cancel₀ h.2.2.ne', one_smul]

theorem internal_cov {e θ} (h : regular e θ) :
    (e⁻¹)ᵀ *ᵥ cov θ = vecT (-(ray e θ 0)) (ray e θ 0 • dir e θ) := by
  rw [← space_ray h, ← eta_vecT, vecT_space, ray_eq h, mulVec_mulVec, eta_mul, one_mulVec]

theorem dot_split (x y : V 4) :
    x ⬝ᵥ y = x 0 * y 0 + space x ⬝ᵥ space y := by
  rw [dotProduct, Fin.sum_univ_succ]
  rfl

theorem dir_unit {e θ} (h : regular e θ) (hn : cov θ ⬝ᵥ raised e (cov θ) = 0) :
    dir e θ ⬝ᵥ dir e θ = 1 := by
  rw [raised_eq, ← ray_eq h, dotProduct_mulVec, ← mulVec_transpose,
    internal_cov h, dot_split, space_vecT, vecT_zero, space_ray h, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul] at hn
  apply mul_left_cancel₀ (mul_ne_zero h.2.2.ne' h.2.2.ne')
  rarith [hn]

theorem tf_dyad (e θ x y) :
    tf e θ (vecMulVec x y) = scrTF (dir e θ) (vecMulVec ((e⁻¹)ᵀ *ᵥ x) ((e⁻¹)ᵀ *ᵥ y)) := by
  rw [tf, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose]

theorem tf_metric {e θ} (h : regular e θ) :
    tf e θ (solderMetric e) = scrTF (dir e θ) ESU.eta := by
  have hi := mul_nonsing_inv e (isUnit_iff_ne_zero.mpr h.1.ne')
  rw [tf, solderMetric, Matrix.mul_assoc, Matrix.mul_assoc _ e e⁻¹, hi, Matrix.mul_one,
    ← Matrix.mul_assoc, ← transpose_mul, hi, transpose_one, Matrix.one_mul]

theorem tf_kernel {e θ} (h : regular e θ) (hn : cov θ ⬝ᵥ raised e (cov θ) = 0)
    (a b : V 4) (r : ℝ) :
    tf e θ (vecMulVec (cov θ) a + vecMulVec b (cov θ) + r • solderMetric e) = 0 := by
  have hu := dir_unit h hn
  have hx : scrProj (dir e θ) *ᵥ space ((e⁻¹)ᵀ *ᵥ cov θ) = 0 := by
    rw [internal_cov h, space_vecT, mulVec_smul, proj_axis hu, smul_zero]
  have ht := tf_lin e θ
  rw [ht.map_add, ht.map_add, ht.map_smul, tf_metric h, scrTF_eta hu, tf_dyad,
    scrTF_die_left hx, tf_dyad, scrTF_die_right hx, smul_zero, add_zero, add_zero]

end Proof

theorem makeAPI : API where
  tf_lin := Proof.tf_lin
  read_lin := Proof.read_lin
  tf_one := Proof.tf_one
  apply_matrix := Proof.apply_matrix
  regular_one := Proof.regular_one
  regular_open := Proof.regular_open
  weight_one := Proof.weight_one
  weight_pos := Proof.weight_pos
  tf_smooth := Proof.tf_smooth
  read_smooth := Proof.read_smooth
  matrix_smooth := Proof.matrix_smooth
  weightAt_smooth := Proof.weightAt_smooth
  tf_kernel := Proof.tf_kernel

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Screen.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Screen
