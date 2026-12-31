module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ConstraintBaseLemmas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevNonlinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import Mathlib.Tactic.ScopedNS
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Constraint variables: identity and estimates implementation

Manuscript Zd1.1. Compute at any point with symmetric data and Riemannian metric
in a neighborhood. For the scalar equation use
`∂ⱼ Hⁱʲ = Hⁱᵇ Γᵃ_ab − Hᵃᵇ Γⁱ_ab`,
from metric compatibility and the determinant derivative. Differentiate; all
derivatives of `Γ` then cancel directly against those in the curvature, leaving
first-order terms. For momentum, write as the covariant divergence of `K`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
noncomputable section
open SmoothBranching.Extensions

section

open Coord _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology

local notation "M" => Mat 3 3
local notation "ι" => Fin 3

section

private def tr : M →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap _ ℝ ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → M} {z : E} {n : ℕ∞ω}

private lemma Extensions.ContDiffAt.matrix_trace (h : ContDiffAt ℝ n f z) :
    ContDiffAt ℝ n (fun y => (f y).trace) z := tr.contDiff.comp_contDiffAt _ h

private lemma Extensions.DifferentiableAt.matrix_trace (h : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun y => (f y).trace) z := tr.differentiableAt.comp z h

private lemma pd_trace {A : V 3 → M} {x : V 3} {d : ι} (h : DifferentiableAt ℝ A x) :
    pd d (fun y => (A y).trace) x = (pd d A x).trace :=
  pd_clm_comp tr h

end

/-! ## Analyticity of lower-order terms -/

private lemma smooth_gamma
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {h : E → M} {dh : E → ι → M} {n : ℕ∞ω}
    (hinv : ContDiffAt ℝ n (fun y => (h y)⁻¹) z) (hdh : ∀ i, ContDiffAt ℝ n (fun y => dh y i) z)
    (i a b : ι) : ContDiffAt ℝ n (fun y => gamma (h y) (dh y) i a b) z :=
  contDiffAt_const.mul (ContDiffAt.sum fun j _ =>
    (hinv.matrix_elem i j).mul
      ((((hdh a).matrix_elem b j).add ((hdh b).matrix_elem a j)).sub ((hdh j).matrix_elem a b)))

private lemma smooth_toH {h : M} (hd : 0 < h.det) : ContDiffAt ℝ ω toH h :=
  contDiffAt_id.matrix_det.smul (contDiffAt_id.matrix_inv hd.ne')

private lemma smooth_fromH {H : M} (hd : 0 < H.det) : ContDiffAt ℝ ω fromH H :=
  (contDiffAt_id.matrix_det.sqrt hd.ne').smul (contDiffAt_id.matrix_inv hd.ne')

open Change.Extensions

public lemma omega_enc {z : M × M} (hd : 0 < z.1.det) : ContDiffAt ℝ ω enc z := by
  have hh : ContDiffAt ℝ ω Prod.fst z := contDiffAt_fst
  have hk : ContDiffAt ℝ ω Prod.snd z := contDiffAt_snd
  have hi := hh.matrix_inv hd.ne'
  exact ((smooth_toH hd).comp z hh).prodMk
    (((hi.matrix_mul hk).matrix_mul hi).sub ((hi.matrix_mul hk).matrix_trace.smul hi))

public lemma omega_dec {z : M × M} (hd : 0 < z.1.det) : ContDiffAt ℝ ω dec z := by
  have hh := (smooth_fromH hd).comp z contDiffAt_fst
  have hk : ContDiffAt ℝ ω Prod.snd z := contDiffAt_snd
  have hA := hh.matrix_mul hk
  exact hh.prodMk ((hA.matrix_mul hh).sub ((hA.matrix_trace.div_const 2).smul hh))

private def joint (z : ℝ × Jet) := lower z.1 z.2

private lemma smooth_joint {z : ℝ × Jet} (hd : 0 < z.2.1.1.det) : ContDiffAt ℝ ω joint z := by
  let h := fun y : ℝ × Jet => (dec y.2.1).1
  let k := fun y : ℝ × Jet => (dec y.2.1).2
  let dh := fun (y : ℝ × Jet) i => fderiv ℝ fromH y.2.1.1 (y.2.2 i)
  let Γ := fun y => gamma (h y) (dh y)
  have hi : ContDiffAt ℝ ω Prod.snd z := contDiffAt_snd
  have hde := (omega_dec (z := z.2.1) hd).comp z hi.fst
  have hh : ContDiffAt ℝ ω h z := hde.fst
  have hk : ContDiffAt ℝ ω k z := hde.snd
  have hdet : 0 < (h z).det := by
    change 0 < (fromH z.2.1.1).det
    rw [det_fromH hd]
    exact Real.sqrt_pos.2 hd
  have hinv := hh.matrix_inv hdet.ne'
  have hdh i : ContDiffAt ℝ ω (fun y => dh y i) z :=
    (((smooth_fromH hd).fderiv_right (by simp)).comp z hi.fst.fst).clm_apply
      ((contDiffAt_pi.mp hi.snd) i)
  have hg (i a b) : ContDiffAt ℝ ω (fun y => Γ y i a b) z :=
    smooth_gamma hinv hdh i a b

  have hH := hi.fst.fst
  have hK := hi.fst.snd
  have hdH i := (contDiffAt_pi.mp hi.snd i).matrix_elem
  have hs : ContDiffAt ℝ ω (fun y => lowScalar y.2.1.1 y.2.2 (Γ y)) z := by
    refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ContDiffAt.sum fun i _ => ?_
    exact (((hdH i a b).mul (hg i a b)).sub ((hdH a a b).mul (hg i i b))).sub
      ((hH.matrix_elem a b).mul (ContDiffAt.sum fun j _ =>
        ((hg i i j).mul (hg j a b)).sub ((hg i a j).mul (hg j i b))))
  have he : ContDiffAt ℝ ω (fun y => extrinsic y.1 (h y) (k y)) z := by
    have hA := hinv.matrix_mul hk
    exact hh.matrix_det.mul
      (((hA.matrix_mul hA).matrix_trace.sub (hA.matrix_trace.pow 2)).add
        (contDiffAt_const.mul contDiffAt_fst))
  have hm : ContDiffAt ℝ ω (fun y => lowMom y.2.1.2 (Γ y)) z :=
    contDiffAt_pi.mpr fun i => ContDiffAt.sum fun j _ => ContDiffAt.sum fun a _ =>
      ((hg j j a).mul (hK.matrix_elem a i)).add ((hg i j a).mul (hK.matrix_elem j a))
  exact (hs.add he).prodMk hm

public lemma omega_lower (Λ : ℝ) {z : Jet} (hd : 0 < z.1.1.det) :
    ContDiffAt ℝ ω (lower Λ) z :=
  (smooth_joint (z := (Λ, z)) hd).comp z (contDiffAt_const.prodMk contDiffAt_id)

private lemma fderiv_joint (Λ : ℝ) {z : Jet} (hd : 0 < z.1.1.det) (v : Jet) :
    fderiv ℝ (lower Λ) z v = fderiv ℝ joint (Λ, z) (0, v) := by
  have hj := (smooth_joint (z := (Λ, z)) hd).differentiableAt (by decide)
  rw [show lower Λ = joint ∘ (fun z => (Λ, z)) from rfl]
  rw [(hj.hasFDerivAt.comp z ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id z))).fderiv]
  rfl

/-! ## Metric compatibility -/

private def conn (Γ : ι → ι → ι → ℝ) (j : ι) : M :=
  Matrix.of fun i a => Γ i j a

private def nablaMat (h k : V 3 → M) (x : V 3) (j : ι) : M :=
  Matrix.of fun a b => nabla h k x j a b

private lemma pd_nabla (h k : V 3 → M) (x : V 3) (j : ι) :
    pd j k x = nablaMat h k x j +
      ((conn (christ h x) j)ᵀ * k x + k x * conn (christ h x) j) := by
  rw [← sub_eq_iff_eq_add]
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib,
    Matrix.transpose_apply, conn, nablaMat, Matrix.of_apply, nabla]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (k x a i)]

variable {x : V 3} {h : V 3 → M}

private lemma metricity [CurvatureAPI] (hh : IsMetricAt 1 h x) (j : ι) :
    pd j h x = (conn (christ h x) j)ᵀ * h x + h x * conn (christ h x) j := by
  have hn : nablaMat h h x j = 0 := by
    ext a b
    rw [nablaMat, Matrix.of_apply, hh.nabla_metric]
    rfl
  rw [pd_nabla h h, hn, zero_add]

private lemma deriv_inv [CurvatureAPI] (hh : IsMetricAt 1 h x) (j : ι) :
    pd j (fun y => (h y)⁻¹) x =
      -(conn (christ h x) j * (h x)⁻¹ + (h x)⁻¹ * (conn (christ h x) j)ᵀ) := by
  have hd := hh.contDiffAt.differentiableAt one_ne_zero
  rw [pd_matrix_inv hd hh.det_ne, metricity hh, mul_add, add_mul, mul_assoc, mul_assoc,
    Matrix.mul_nonsing_inv _ hh.isUnit_det, mul_one,
    Matrix.nonsing_inv_mul_cancel_left _ _ hh.isUnit_det, add_comm]

private lemma deriv_det [CurvatureAPI] (hh : IsMetricAt 1 h x) (j : ι) :
    pd j (fun y => (h y).det) x = (h x).det * (2 * (conn (christ h x) j).trace) := by
  have hd := hh.contDiffAt.differentiableAt one_ne_zero
  rw [pd_det hd hh.det_ne, metricity hh, mul_add,
    Matrix.nonsing_inv_mul_cancel_left _ _ hh.isUnit_det, Matrix.trace_add,
    ← mul_assoc, Matrix.trace_mul_comm _ (h x),
    Matrix.mul_nonsing_inv_cancel_left _ _ hh.isUnit_det,
    Matrix.trace_transpose, two_mul]

/-! ## Single divergence -/

private lemma cancel_double (p n : ι → ι → ℝ) :
    ∑ b, ∑ a, (2 * p b a - (n b a + p a b)) = ∑ b, ∑ a, (p b a - n b a) := by
  have swap : (∑ b, ∑ a, p a b) = ∑ b, ∑ a, p b a := Finset.sum_comm
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, swap]
  ring

private lemma div_algebra (Γ : ι → ι → ι → ℝ) (H : M)
    (hs : ∀ i a b, Γ i a b = Γ i b a) (i : ι) :
    ∑ b, ((2 * (conn Γ b).trace) • H -
      (conn Γ b * H + H * (conn Γ b)ᵀ)) i b =
    ∑ b, ∑ a, (H i b * Γ a a b - H a b * Γ i a b) := by
  rw [← cancel_double (fun b a => H i b * Γ a a b) (fun b a => H a b * Γ i a b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    conn, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hs a b a, hs i b a]
  ring

public lemma div_H [CurvatureAPI] (hh : IsMetricAt 1 h x) (i : ι) :
    ∑ j, pd j (toH ∘ h) x i j =
      ∑ b, ∑ a, (toH (h x) i b * christ h x a a b - toH (h x) a b * christ h x i a b) := by
  rw [← div_algebra _ _ hh.christ_symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd := hh.contDiffAt.differentiableAt one_ne_zero
  change pd j (fun y => (h y).det • (h y)⁻¹) x i j = _
  rw [pd_fun_smul hd.matrix_det (hd.matrix_inv hh.det_ne), deriv_inv hh, deriv_det hh]
  simp only [toH, mul_smul_comm, smul_mul_assoc, smul_neg, smul_add, smul_smul,
    mul_comm (h x).det, sub_eq_add_neg]

/-! ## Double divergence calculation -/

section

variable {d : ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- A helper to compute the derivative of the single-divergence identity.

private def HasPD (x : V 3) (d : ι) (f : V 3 → E) (v : E) : Prop :=
  DifferentiableAt ℝ f x ∧ pd d f x = v

namespace HasPD

private lemma self (d : ι) {f : V 3 → E} (hf : DifferentiableAt ℝ f x) :
    HasPD x d f (pd d f x) := ⟨hf, rfl⟩

private lemma sub {f g : V 3 → E} {v w : E} (hf : HasPD x d f v) (hg : HasPD x d g w) :
    HasPD x d (fun y => f y - g y) (v - w) :=
  ⟨hf.1.sub hg.1, by rw [pd_fun_sub hf.1 hg.1, hf.2, hg.2]⟩

private lemma mul {f g : V 3 → ℝ} {v w : ℝ} (hf : HasPD x d f v) (hg : HasPD x d g w) :
    HasPD x d (fun y => f y * g y) (v * g x + f x * w) :=
  ⟨DifferentiableAt.mul hf.1 hg.1, by rw [pd_fun_mul hf.1 hg.1, hf.2, hg.2]⟩

private lemma sum {f : ι → V 3 → ℝ} {v : ι → ℝ} (hf : ∀ i, HasPD x d (f i) (v i)) :
    HasPD x d (fun y => ∑ i, f i y) (∑ i, v i) := by
  refine ⟨DifferentiableAt.fun_sum (fun i _ => (hf i).1), ?_⟩
  rw [pd_fun_sum (fun i _ => (hf i).1)]
  exact Finset.sum_congr rfl fun i _ => (hf i).2

private lemma app {f : V 3 → ι → E} {v : ι → E} (hf : HasPD x d f v) (i : ι) :
    HasPD x d (fun y => f y i) (v i) :=
  ⟨differentiableAt_pi.mp hf.1 i, by rw [pd_apply hf.1, hf.2]⟩

private lemma entry {f : V 3 → M} {v : M} (hf : HasPD x d f v) (i j : ι) :
    HasPD x d (fun y => f y i j) (v i j) :=
  ⟨hf.1.matrix_elem i j, by rw [pd_matrix_elem hf.1, hf.2]⟩

end HasPD
end

private lemma rearrange (p n : ι → ι → ι → ℝ) :
    ∑ i, ∑ b, ∑ a, (p i b a - n i b a) =
    ∑ a, ∑ b, ∑ i, (p a b i - n i b a) := by
  simp only [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

-- Two product rule terms, kept separate for rearranging the sums.

private def pterm (H : V 3 → M) (Γ : V 3 → T3 3) (x : V 3) (i b a : ι) :=
  pd i H x i b * Γ x a a b + H x i b * pd i Γ x a a b

private def nterm (H : V 3 → M) (Γ : V 3 → T3 3) (x : V 3) (i b a : ι) :=
  pd i H x a b * Γ x i a b + H x a b * pd i Γ x i a b

private lemma dd_div {H : V 3 → M} {Γ : V 3 → T3 3} (hH : ContDiffAt ℝ 2 H x)
    (hc : DifferentiableAt ℝ Γ x)
    (hdiv : ∀ i,
      (fun y => ∑ j, pd j H y i j) =ᶠ[𝓝 x]
      (fun y => ∑ b, ∑ a, (H y i b * Γ y a a b - H y a b * Γ y i a b))) :
    ∑ i, ∑ j, pd i (pd j H) x i j =
      ∑ a, ∑ b, ∑ i, (pterm H Γ x a b i - nterm H Γ x i b a) := by
  rw [← rearrange]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd (j : ι) : DifferentiableAt ℝ (pd j H) x :=
    (hH.pd j (m := 1) (by decide)).differentiableAt (by decide)
  have he := HasPD.self i (hH.differentiableAt (by decide))
  have hf a b c := (((HasPD.self i hc).app a).app b).app c
  exact (HasPD.sum fun j => (HasPD.self i (hd j)).entry i j).2.symm.trans <|
    (hdiv i).pd_eq.trans <|
      (HasPD.sum fun b => HasPD.sum fun a =>
        ((he.entry i b).mul (hf a a b)).sub ((he.entry a b).mul (hf i a b))).2

private lemma scalar_cancel {H : V 3 → M} (hh : (h x).IsSymm) (hH : H x = toH (h x)) :
    -(h x).det * scalar h x =
      (∑ a, ∑ b, ∑ i, (pterm H (christ h) x a b i - nterm H (christ h) x i b a)) +
      lowScalar (H x) (fun i => pd i H x) (christ h x) := by
  rw [scalar, Finset.sum_comm, lowScalar]
  conv_lhs => simp only [ricci, Matrix.of_apply, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun i _ => ?_
  have hcoef : -(h x).det * (h x)⁻¹ b a = -(H x a b) := by
    rw [hH, toH, Matrix.smul_apply, smul_eq_mul, neg_mul, hh.inv.apply a b]
  rw [← mul_assoc, hcoef]
  unfold pterm nterm riemannUp
  ring

private lemma scalar_identity [CurvatureAPI]
    (hm : ∀ᶠ y in 𝓝 x, IsMetricAt 2 h y) (hp : 0 < (h x).det) :
    -(h x).det * scalar h x =
      (∑ i, ∑ j, pd i (pd j (toH ∘ h)) x i j) +
      lowScalar (toH (h x)) (fun i => pd i (toH ∘ h) x) (christ h x) := by
  have hh := hm.self_of_nhds
  have hH : ContDiffAt ℝ 2 (toH ∘ h) x :=
    ((smooth_toH hp).of_le (by decide)).comp x hh.contDiffAt
  have hc : DifferentiableAt ℝ (christ h) x :=
    have hi := (hh.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)).contDiffAt.matrix_inv hh.det_ne
    have hcc : ContDiffAt ℝ 1 (christ h) x := contDiffAt_pi.mpr fun i =>
      contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b =>
        smooth_gamma hi (dh := fun y j => pd j h y) (fun j => hh.contDiffAt.pd j (by decide)) i a b
    hcc.differentiableAt one_ne_zero
  rw [dd_div hH hc]
  · exact scalar_cancel hh.isSymm rfl
  intro i
  exact hm.mono fun _ hy => div_H (hy.of_le (by decide)) i

/-! ## Momentum -/

-- Covariant derivative of K = same raising + trace-reversal applied to ∇k.
-- Here g is the inverse metric, q the covariant derivative of k, A the connection matrix,
-- and d throughout denotes ordinary partial differentiation, all in a fixed direction.

private lemma raise_algebra (g k dg dk q A : M)
    (hg : dg = -(A * g + g * Aᵀ))
    (hq : dk = q + (Aᵀ * k + k * A)) :
    let B := g * k
    let dB := dg * k + g * dk
    let K := B * g - B.trace • g
    let dK := dB * g + B * dg - (dB.trace • g + B.trace • dg)
    dK + (A * K + K * Aᵀ) = g * q * g - (g * q).trace • g := by
  intro B dB K
  have hb : dB = g * q + (B * A - A * B) := by
    dsimp only [dB, B]
    rw [hg, hq]
    simp only [neg_mul, add_mul, mul_add, mul_assoc]
    abel
  have ht : dB.trace = (g * q).trace := by
    rw [hb, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_mul_comm B A, sub_self, add_zero]
  dsimp only [K]
  rw [ht, hb, hg]
  simp only [mul_neg, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    smul_neg, smul_add, mul_assoc]
  abel

variable {k : V 3 → M}

private lemma deriv_K [CurvatureAPI] (hh : IsMetricAt 1 h x) (hk : DifferentiableAt ℝ k x) (j : ι) :
    pd j (fun y => toK (h y) (k y)) x +
      (conn (christ h x) j * toK (h x) (k x) + toK (h x) (k x) * (conn (christ h x) j)ᵀ) =
      (h x)⁻¹ * nablaMat h k x j * (h x)⁻¹ -
        ((h x)⁻¹ * nablaMat h k x j).trace • (h x)⁻¹ := by
  have hg := (hh.contDiffAt.differentiableAt one_ne_zero).matrix_inv hh.det_ne
  have hb := hg.matrix_mul hk
  unfold toK
  rw [pd_fun_sub (hb.matrix_mul hg) (hb.matrix_trace.fun_smul hg), pd_matrix_mul hb hg,
    pd_fun_smul hb.matrix_trace hg, pd_trace hb, pd_matrix_mul hg hk]
  exact raise_algebra _ _ _ _ _ _ (deriv_inv hh _) (pd_nabla h k x j)

private lemma momentum_algebra {g : M} (hg : g.IsSymm) (q : ι → M) (i : ι) :
    ∑ j, (g * q j * g - (g * q j).trace • g) j i =
    ∑ a, g i a * ∑ j, ∑ b, g j b * (q j b a - q a j b) := by
  have ht (B : M) : (g * B).trace = ∑ j, ∑ b, g j b * B j b := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by
      rw [hg.apply j b, mul_comm]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ht,
    mul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun b _ => ?_
    rw [hg.apply i a, mul_comm]
  · exact Finset.sum_congr rfl fun a _ => by rw [hg.apply i a, mul_comm]

private lemma momentum_identity [CurvatureAPI] (hh : IsMetricAt 1 h x) (hk : DifferentiableAt ℝ k x)
    (hs : ∀ᶠ y in 𝓝 x, (k y).IsSymm) (i : ι) :
    ((h x)⁻¹ *ᵥ mom h k x) i =
      (∑ j, pd j (fun y => toK (h y) (k y)) x i j) +
      lowMom (toK (h x) (k x)) (christ h x) i := by
  symm
  refine Eq.trans ?_ (momentum_algebra hh.isSymm.inv (nablaMat h k x) i)
  rw [lowMom, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← deriv_K hh hk, Matrix.add_apply, Matrix.add_apply]
  congr 1
  · apply Matrix.IsSymm.apply
    apply pd_symm
    exact (hh.eventually_isSymm.and hs).mono fun _ h => toK_symm h.1 h.2
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, conn, Matrix.of_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_comm _ (toK (h x) (k x) j a)]

/-! ## Recover the connection and assemble the two constraints -/

private lemma gamma_eq (hh : IsMetricAt 1 h x)
    (hp : ∀ᶠ y in 𝓝 x, 0 < (h y).det) :
    gamma (h x) (fun i => fderiv ℝ fromH (toH (h x)) (pd i (toH ∘ h) x)) = christ h x := by
  have hd := hp.self_of_nhds
  have hH : DifferentiableAt ℝ (toH ∘ h) x :=
    ((smooth_toH hd).differentiableAt (by decide)).comp x
      (hh.contDiffAt.differentiableAt one_ne_zero)
  have ht : 0 < (toH (h x)).det := by rw [det_toH hd]; positivity
  have hf : DifferentiableAt ℝ fromH ((toH ∘ h) x) :=
    (smooth_fromH ht).differentiableAt (by decide)
  have he : fromH ∘ (toH ∘ h) =ᶠ[𝓝 x] h :=
    hp.mono fun _ hy => fromH_toH hy
  change _ = gamma (h x) (fun i => pd i h x)
  exact congrArg (gamma (h x)) (funext fun i => (pd_comp hf hH).symm.trans he.pd_eq)

private theorem identity_at [CurvatureAPI] (Λ : ℝ) {w : Pair}
    (hw : ∀ᶠ y in 𝓝 x, (w y).1.PosDef ∧ (w y).2.IsSymm) (hc : ContDiffAt ℝ 2 w x) :
    Res Λ w x = L (encode w) x + N Λ (encode w) x := by
  let h := fst w
  let k := snd w
  have hp : ∀ᶠ y in 𝓝 x, 0 < (h y).det := hw.mono fun _ hy => hy.1.det_pos
  have hd := hp.self_of_nhds
  have hm : ∀ᶠ y in 𝓝 x, IsMetricAt 2 h y := by
    filter_upwards [hc.eventually (by decide), hw.eventually_nhds] with y hc hw
    exact ⟨hc.fst, hw.mono fun _ hy => hy.1.isSymm, hw.self_of_nhds.1.det_pos.ne'⟩
  have hh := hm.self_of_nhds
  have hh1 : IsMetricAt 1 h x := hh.of_le (by decide)
  have hk : DifferentiableAt ℝ k x := hc.snd.differentiableAt (by decide)
  have hN : N Λ (encode w) x =
      (lowScalar (toH (h x)) (fun i => pd i (toH ∘ h) x) (christ h x) + extrinsic Λ (h x) (k x),
       lowMom (toK (h x) (k x)) (christ h x)) := by
    have hinv : dec (enc (w x)) = w x := dec_enc hd
    simp only [N, lower, jet, encode, hinv]
    rw [← gamma_eq hh1 hp]
    rfl
  rw [hN]
  apply Prod.ext
  · change -(h x).det * (ham h k x - 2 * Λ) =
      (∑ i, ∑ j, pd i (pd j (toH ∘ h)) x i j) + (_ + extrinsic Λ (h x) (k x))
    rw [← add_assoc, ← scalar_identity hm hd]
    simp only [ham, extrinsic]
    ring
  · exact funext (momentum_identity hh1 hk (hw.mono fun _ hy => hy.2))

end

/-!
# Sobolev estimates for constraint variables

The lower-order map `N` factors through `jet`, a bounded linear map from
pair-balls (`H^(m+1) × H^m`) to order `m` balls. Its jet formula is smooth
on a neighborhood of the compact range at the base point. Thus Sobolev
composition estimates give polynomial Lipschitz bounds at all levels and a
strict linearization estimate at the low level. Similarly, to bound the
change itself, estimate the first component separately to preserve its
extra derivative.
-/

open PDE _root_.Filter _root_.Set
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff

variable {m : ℕ} {v₀ v w : Pair} {a b : ℝ}

/-! ## Linearity and locality -/

private lemma jet_bound (hm : 6 ≤ m) (hv : PairBall m v a) : HBall m (jet v) a :=
  hv.both.prodMk_same (HBall.pi fun i => hv.1.pd (by omega) le_rfl i)

private lemma diff_fst (hv : PairBall 6 v a) : Differentiable ℝ (fst v) :=
  (hv.1.contDiff_one (by decide)).differentiable one_ne_zero

private lemma jet_sub (hv : PairBall 6 v a) (hw : PairBall 6 w b) :
    jet (v - w) = jet v - jet w :=
  funext fun x => Prod.ext rfl (funext fun _ => pd_sub (diff_fst hv x) (diff_fst hw x))

private lemma jet_smul (c : ℝ) (v : Pair) : jet (c • v) = c • jet v :=
  funext fun _ => Prod.ext rfl (funext fun _ => pd_const_smul c)

private lemma DN_add (Λ : ℝ) (v₀ : Pair) (hv : PairBall 6 v a) (hw : PairBall 6 w b) :
    DN Λ v₀ (v + w) = DN Λ v₀ v + DN Λ v₀ w := by
  have hj : jet v = jet (v + w) - jet w := by rw [← jet_sub (hv.add hw) hw, add_sub_cancel_right]
  funext x
  rw [DN, ← eq_sub_iff_add_eq.mp hj, Pi.add_apply, map_add]
  rfl

private lemma DN_smul (Λ : ℝ) (v₀ : Pair) (c : ℝ) (v : Pair) :
    DN Λ v₀ (c • v) = c • DN Λ v₀ v := by
  funext x
  rw [DN, jet_smul, Pi.smul_apply, map_smul]
  rfl

private lemma N_local (Λ : ℝ) {D : Set (V 3)} (hD : IsClosed D)
    (hs : Function.support (v - w) ⊆ D) : Function.support (N Λ v - N Λ w) ⊆ D := by
  intro x hx
  by_contra hn
  have hn' : ∀ᶠ y in 𝓝 x, y ∉ D := hD.isOpen_compl.mem_nhds hn
  have he : v =ᶠ[𝓝 x] w := hn'.mono fun _ hy =>
    sub_eq_zero.mp (not_not.mp (fun h => hy (hs h)))
  have he' : fst v =ᶠ[𝓝 x] fst w := he.mono fun _ h => congrArg Prod.fst h
  exact hx (sub_eq_zero.mpr <| congrArg (lower Λ) <|
    Prod.ext he.eq_of_nhds (funext fun _ => he'.pd_eq))

private lemma jet_sub_bound (hm : 6 ≤ m) (hv : PairBall 6 v a) (hw : PairBall 6 w b)
    {r : ℝ} (h : PairBall m (v - w) r) : HBall m (jet v - jet w) r := by
  rw [← jet_sub hv hw]
  exact jet_bound hm h

/-! ## Compact range -/

private lemma jet_range (h₀ : PairBall 6 v₀ a) {s : Set Jet}
    (hs : ∀ x, s ∈ 𝓝 (jet v₀ x)) :
    ∃ δ > 0, ∃ K : Set Jet, IsCompact K ∧ K ⊆ s ∧
      ∀ {v}, PairBall 6 (v - v₀) δ → ∀ x, jet v x ∈ K := by
  have h := jet_bound le_rfl h₀
  have hc := isCompact_cube.image h.continuous
  obtain ⟨r, hr, hsub⟩ := hc.exists_cthickening_subset_open isOpen_interior (t := interior s)
    (by rintro _ ⟨x, _, rfl⟩; exact mem_interior_iff_mem_nhds.mpr (hs x))
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt hr embConst
  refine ⟨δ, hδ, _, hc.cthickening, hsub.trans interior_subset, fun {v} hv x => ?_⟩
  have hd := jet_sub_bound le_rfl (hv.of_sub_right h₀) h₀ hv
  apply Metric.mem_cthickening_of_dist_le _ (jet v₀ x) _ _
  · obtain ⟨y, hy, e⟩ := h.periodic.exists_mem_cube x
    exact ⟨y, hy, e⟩
  rw [dist_eq_norm_sub]
  exact (hd.norm_le (by decide) x).trans hsmall.le

private lemma stable (hv : Valid v₀) (h₀ : PairBall 6 v₀ a) :
    ∃ δ > 0, ∀ {w : Pair}, IsSymm w → PairBall 6 (w - v₀) δ → Valid w := by
  obtain ⟨δ, hδ, K, _, hk, h⟩ := jet_range h₀ (s := {z | z.1.1.IsSymm → z.1.1.PosDef}) fun x =>
    (continuous_fst.fst.continuousAt (x := jet v₀ x)).eventually (hv.2 x).eventually_symm
  exact ⟨δ, hδ, fun {_} hs hw => ⟨hs, fun x => hk (h hw x) (hs x).1⟩⟩

private lemma jet_det (hv : Valid v₀) (h₀ : PairBall 6 v₀ a) :
    ∃ δ > 0, ∃ K : Set Jet, IsCompact K ∧ (∀ z ∈ K, 0 < z.1.1.det) ∧
      ∀ {v}, PairBall 6 (v - v₀) δ → ∀ x, jet v x ∈ K := by
  obtain ⟨δ, hδ, K, hK, hk, h⟩ := jet_range h₀ (s := {z | 0 < z.1.1.det}) fun x =>
    continuous_fst.fst.matrix_det.continuousAt (Ioi_mem_nhds (hv.2 x).det_pos)
  exact ⟨δ, hδ, K, hK, fun _ hz => hk hz, h⟩

/-! ## Polynomial controls -/

section

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u u' : V 3 → E} {Λ₀ Λ Λ' δ : ℝ} {K : Set E} {n : ℕ}

private def param (Λ : ℝ) (u : V 3 → E) (x : V 3) := (Λ, u x)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma param_range (h : |Λ - Λ₀| ≤ δ) (hu : ∀ x, u x ∈ K) :
    ∀ x, param Λ u x ∈ Metric.closedBall Λ₀ δ ×ˢ K :=
  fun x => ⟨Metric.mem_closedBall.mpr (by rwa [Real.dist_eq]), hu x⟩

private lemma param_ball (h : |Λ - Λ₀| ≤ δ) (hu : HBall n u a) :
    HBall n (param Λ u) ((|Λ₀| + δ) + a) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h
  refine HBall.prodMk_same ?_ (hu.mono (le_add_of_nonneg_left (by positivity)))
  refine (HBall.const _ _).mono ?_
  rw [Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub Λ Λ₀, hu.nonneg]

private lemma param_sub (h : |Λ - Λ'| ≤ a) (hu : HBall n (u - u') a) :
    HBall n (param Λ u - param Λ' u') a :=
  HBall.prodMk_same ((HBall.const _ _).mono (by rwa [Real.norm_eq_abs])) hu

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private lemma estimate_joint {Φ : ℝ × E → F} (hδ : 0 < δ)
    (hn : 4 ≤ n) (hK : IsCompact K) (hΦ : ∀ z : ℝ × E, z.2 ∈ K → ContDiffAt ℝ ∞ Φ z)
    (I : Pair → V 3 → E)
    (hball : ∀ {v p}, PairBall m v p → HBall n (I v) p)
    (hsub : ∀ {v w p}, PairBall m v p → PairBall m w p → I (v - w) = I v - I w)
    (hr : ∀ {v}, PairBall 6 (v - v₀) δ → ∀ x, I v x ∈ K) :
    ∃ C, EstΛ m Λ₀ v₀ δ (fun Λ v => Φ ∘ param Λ (I v)) (HBall n) C := by
  have hc := (isCompact_closedBall Λ₀ δ).prod hK
  obtain ⟨A, hA, hb⟩ := comp_compact_poly_estimate hn hc
    (fun z hz => (hΦ z hz.2).of_le (WithTop.coe_le_coe.mpr le_top))
  obtain ⟨B, hB, hl⟩ := comp_lip_poly_estimate hn hc
    (fun z hz => (hΦ z hz.2).of_le (by
      rw [← Nat.cast_add_one]
      exact WithTop.coe_le_coe.mpr le_top))
  let C := Rate.const (max A B) (hA.le.trans (le_max_left ..)) *
    (1 + (Rate.const (|Λ₀| + δ) (by positivity) + Rate.X)) ^ n
  have hh {p D : ℝ} (hp : 0 ≤ p) (hD : D ≤ max A B) :
      D * (1 + ((|Λ₀| + δ) + p)) ^ n ≤ C p := mul_le_mul_of_nonneg_right hD (by positivity)
  refine ⟨C, ?_, ?_⟩
  · intro Λ v p h _ hv hvp
    exact (hb (param_ball h (hball hvp)) (param_range h (hr hv))).mono
      (hh hvp.nonneg (le_max_left ..))
  · intro Λ Λ' v w p a h h' _ _ hv hw hvp hwp hd ha
    have hs := hball ha
    rw [hsub hvp hwp] at hs
    exact (hl (param_ball h (hball hvp)) (param_ball h' (hball hwp))
      (param_range h (hr hv)) (param_range h' (hr hw)) (param_sub hd hs)).mono
      (mul_le_mul_of_nonneg_right (hh hvp.nonneg (le_max_right ..)) ha.nonneg)

private lemma estimate {Φ : E → F} (hδ : 0 < δ)
    (hn : 4 ≤ n) (hK : IsCompact K) (hΦ : ∀ z ∈ K, ContDiffAt ℝ ∞ Φ z)
    (I : Pair → V 3 → E)
    (hball : ∀ {v p}, PairBall m v p → HBall n (I v) p)
    (hsub : ∀ {v w p}, PairBall m v p → PairBall m w p → I (v - w) = I v - I w)
    (hr : ∀ {v}, PairBall 6 (v - v₀) δ → ∀ x, I v x ∈ K) :
    ∃ C, Est m v₀ δ (fun v => Φ ∘ I v) (HBall n) C := by
  obtain ⟨C, hc⟩ := estimate_joint (Λ₀ := 0) (Φ := Φ ∘ Prod.snd) hδ hn hK
    (fun z hz => (hΦ _ hz).comp z contDiffAt_snd) I hball hsub hr
  have hz : |(0 : ℝ) - 0| ≤ δ := by simpa using hδ.le
  exact ⟨C, hc.bound hz, fun s t h g p q a =>
    hc.lip hz hz s t h g p q (by simpa using a.nonneg) a⟩

end

private lemma estimate_N (Λ₀ : ℝ) (hv : Valid v₀) (h₀ : PairBall 6 v₀ a) :
    ControlsΛ Λ₀ v₀ N HBall := by
  obtain ⟨δ, hδ, K, hK, hk, hr⟩ := jet_det hv h₀
  refine ⟨δ, hδ, fun m hm => ?_⟩
  exact estimate_joint hδ (by omega) hK (fun z hz => (smooth_joint (hk _ hz)).of_le le_top)
    jet (jet_bound hm) (fun h h' => jet_sub (h.lower hm) (h'.lower hm)) hr

local notation "M" => Mat 3 3

private lemma estimate_change (hv : Valid v₀) (h₀ : PairBall 6 v₀ a)
    (f : M → M) (g : M × M → M)
    (hf : ∀ h, 0 < h.det → ContDiffAt ℝ ∞ f h)
    (hg : ∀ z, 0 < z.1.det → ContDiffAt ℝ ∞ g z) :
    Controls v₀ (fun v x => (f (v x).1, g (v x))) PairBall := by
  obtain ⟨δ, hδ, K, hK, hk, hr⟩ := jet_det hv h₀
  refine ⟨δ, hδ, fun m hm => ?_⟩
  obtain ⟨A, ha⟩ : ∃ A, Est m v₀ δ (fun v => f ∘ fst v) (HBall (m + 1)) A :=
    estimate hδ (by omega) (hK.image continuous_fst.fst)
      (by rintro _ ⟨z, hz, rfl⟩; exact hf _ (hk z hz))
      fst (fun h => h.1) (fun _ _ => rfl) (fun h x => ⟨_, hr h x, rfl⟩)
  obtain ⟨B, hb⟩ : ∃ B, Est m v₀ δ (fun v => g ∘ v) (HBall m) B :=
    estimate hδ (by omega) (hK.image continuous_fst)
      (by rintro _ ⟨z, hz, rfl⟩; exact hg _ (hk z hz))
      id PairBall.both (fun _ _ => rfl) (fun h x => ⟨_, hr h x, rfl⟩)
  have hA {p} (hp : 0 ≤ p) : A p ≤ (A + B) p := le_add_of_nonneg_right (B.nonneg hp)
  have hB {p} (hp : 0 ≤ p) : B p ≤ (A + B) p := le_add_of_nonneg_left (A.nonneg hp)
  refine ⟨A + B, ?_, ?_⟩
  · intro v p hs hv hp
    exact ⟨(ha.bound hs hv hp).mono (hA hp.nonneg), (hb.bound hs hv hp).mono (hB hp.nonneg)⟩
  · intro v v' p d hs hs' hv hv' hp hp' hd
    exact ⟨(ha.lip hs hs' hv hv' hp hp' hd).mono
      (mul_le_mul_of_nonneg_right (hA hp.nonneg) hd.nonneg),
      (hb.lip hs hs' hv hv' hp hp' hd).mono
      (mul_le_mul_of_nonneg_right (hB hp.nonneg) hd.nonneg)⟩

/-! ## Linearization -/

private lemma lowerOrder (Λ : ℝ) (hv : Valid v₀) (h₀ : PairBall 6 v₀ a) :
    LowerOrder (DN Λ v₀) := by
  refine ⟨DN_add Λ v₀, fun c {_ _} _ => DN_smul Λ v₀ c _, ?_⟩
  obtain ⟨δ, hδ, K, hK, hk, hr⟩ := jet_det hv h₀
  have hc : ∀ z ∈ K, ContDiffAt ℝ (6 : ℕ) (fderiv ℝ (lower Λ)) z :=
    fun z hz => (omega_lower Λ (hk z hz)).fderiv_right (by decide)
  obtain ⟨A, hA, hc'⟩ := comp_compact_estimate (by decide) hK hc a
  have hJ := hc' (jet_bound le_rfl h₀) (hr (by
    rw [sub_self]; exact PairBall.zero_of_nonneg hδ.le))
  obtain ⟨B, hB, hb⟩ := mul_estimate (ContinuousLinearMap.id ℝ (Jet →L[ℝ] ℝ × V 3))
    (le_refl 6) le_rfl (by decide)
  exact ⟨B * A, mul_pos hB hA, fun h => hb hJ (jet_bound le_rfl h)⟩

private lemma operator (Λ₀ : ℝ) (hv : Valid v₀) (h₀ : PairBall 6 v₀ a) :
    Contract.Operator N (DN Λ₀ v₀) Λ₀ v₀ := by
  refine ⟨?_, ?_, fun hD => N_local _ hD⟩
  case refine_2 =>
    obtain ⟨δ, hδ, h⟩ := estimate_N Λ₀ hv h₀
    refine ⟨δ, hδ, fun m hm => ?_⟩
    obtain ⟨C, hc⟩ := h m hm
    exact ⟨C, fun h h' d s s' b b' p p' => hc.lip h h' s s' b b' p p' d⟩
  intro ε hε
  obtain ⟨r, hr, K, hK, hk, h⟩ := jet_det hv h₀
  obtain ⟨C, hC, hs⟩ := comp_strict_estimate (show 4 ≤ 6 by decide)
    ((isCompact_closedBall Λ₀ r).prod hK)
    (fun z hz => (smooth_joint (hk _ hz.2)).of_le (by decide)) (|Λ₀| + r + (r + a))
  obtain ⟨t, ht, hsmall⟩ := exists_pos_mul_lt hε C
  refine ⟨min r t, lt_min hr ht, ?_⟩
  intro Λ v w d hΛ _ _ hv hw hd
  have hmin : C * min r t ≤ ε :=
    (mul_le_mul_of_nonneg_left (min_le_right ..) hC.le).trans hsmall.le
  have hv' := hv.mono (min_le_left ..)
  have hw' := hw.mono (min_le_left ..)
  have h₀' : PairBall 6 (v₀ - v₀) r := by
    rw [sub_self]; exact PairBall.zero_of_nonneg hr.le
  have hvj := hv'.of_sub_right h₀
  have hwj := hw'.of_sub_right h₀
  have e₀ : |Λ₀ - Λ₀| ≤ r := by simpa using hr.le
  have e := hΛ.trans (min_le_left ..)
  have he : DN Λ₀ v₀ (v - w) = fun x => fderiv ℝ joint
      (param Λ₀ (jet v₀) x) (param Λ (jet v) x - param Λ (jet w) x) := by
    funext x
    rw [DN, jet_sub hvj hwj, fderiv_joint _ (hk _ (h h₀' x)), Pi.sub_apply]
    simp only [param, Prod.mk_sub_mk, sub_self]
  rw [he]
  exact (hs
    (param_ball e (jet_bound le_rfl hvj))
    (param_ball e (jet_bound le_rfl hwj))
    (param_ball e₀ (jet_bound le_rfl (h₀'.of_sub_right h₀)))
    (param_range e (h hv')) (param_range e (h hw')) (param_range e₀ (h h₀'))
    (param_sub hΛ (jet_sub_bound le_rfl hvj h₀ hv))
    (param_sub hΛ (jet_sub_bound le_rfl hwj h₀ hw))
    (param_sub (by simpa using hd.nonneg) (jet_sub_bound le_rfl hvj hwj hd))).mono
    (mul_le_mul_of_nonneg_right hmin hd.nonneg)

public theorem makeAPI [CurvatureAPI] : API where
  identity_at Λ _ _ := identity_at Λ
  identity Λ _ _ hw ha := by
    have hc : ContDiff ℝ 2 _ := ha.both.contDiff (show 2 + 2 ≤ 6 by decide)
    funext x
    exact identity_at Λ (.of_forall fun y => ⟨hw.2 y, (hw.1 y).2⟩) hc.contDiffAt
  enc hd := (omega_enc hd).of_le le_top
  dec hd := (omega_dec hd).of_le le_top
  lower Λ _ hd := (omega_lower Λ hd).of_le le_top
  stable := stable
  estimate_encode hv ha :=
    estimate_change hv ha toH (fun z => (enc z).2)
      (fun _ hd => (smooth_toH hd).of_le le_top) (fun _ hd => (omega_enc hd).snd.of_le le_top)
  estimate_decode hv ha :=
    estimate_change hv ha fromH (fun z => (dec z).2)
      (fun _ hd => (smooth_fromH hd).of_le le_top) (fun _ hd => (omega_dec hd).snd.of_le le_top)
  estimate_N Λ _ _ := estimate_N Λ
  operator Λ _ _ := operator Λ
  lowerOrder Λ _ _ := lowerOrder Λ

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Constraint.Change.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change
