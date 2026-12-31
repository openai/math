module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.GateEinsteinScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Palatini.PalatiniGeom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Quadratic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Retraction
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg

open scoped Names

open_stabilization_methods

/-!
# Chart geometry for the Einstein operators (Ma2.1, Ha2.1)

To identify the Euler expression with Einstein's, we reconstruct
the Lagrangian as a Palatini envelope. The densitized inverse
`dens` has derivative −2·`dewitt`. Compatibility gives stationarity in
the trace-adjusted connection `A`, so varying the metric alone computes
the Euler expression. This strategy shares calculations with the higher
interaction analysis (`PalatiniGeom`).

Also: interprets the density divergence and deduces identities
from the chart geometry. Provides `GeometryAPI`.

Then covariance, gauge variation, constraint propagation for the
reduced system, culminating in `makeReducedAPI`.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.TensorLinear
open SmoothBranching SmoothBranching.EAlg

open _root_.Matrix SmoothBranching.WJ _root_.Filter
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4

section Euler

/-! ### Linear changes of coordinate, for both slots -/

section
variable {S : M}

theorem pullCov_sharp (hS : S.det ≠ 0) (g ζ) :
    S *ᵥ (mat (pullMat S *ᵥ g))⁻¹ *ᵥ Sᵀ *ᵥ ζ = (mat g)⁻¹ *ᵥ ζ := by
  rw [mulVec_mulVec ζ, inv_mat_pullMat_transpose hS, mulVec_mulVec,
    ← Matrix.mul_assoc, mul_inv_mat hS, Matrix.one_mul]

public theorem lorenz_pullCov (hS : S.det ≠ 0) (g ζ k) :
    lorenz (pullMat S *ᵥ g) (Sᵀ *ᵥ ζ) *ᵥ pullMat S *ᵥ k =
      Sᵀ *ᵥ lorenz g ζ *ᵥ k := by
  rw [lorenz_mulVec, lorenz_mulVec, rev_pullMat hS, mat_pullMat, ← mulVec_mulVec,
    pullCov_sharp hS, ← mulVec_mulVec]

public theorem symGauge_pullCov (S : M) (ζ v) :
    symGauge (Sᵀ *ᵥ ζ) *ᵥ Sᵀ *ᵥ v = pullMat S *ᵥ symGauge ζ *ᵥ v := by
  apply mat_injective
  rw [mat_pullMat]
  apply ext_mulVec
  intro x
  apply ext_dot
  intro y
  rw [dotProduct_comm, dotProduct_comm _ y, ← mulVec_mulVec, ← mulVec_mulVec, dot_mv _ Sᵀ,
    transpose_transpose, eval_symGauge, eval_symGauge]
  simp only [mv_dot S]

theorem transpose_pull_weigh (hS : S.det ≠ 0) (k) :
    (pullMat S)ᵀ *ᵥ weigh S *ᵥ k = |S.det| • k := by
  apply ext_dot
  intro v
  rw [mv_dot, transpose_transpose, weigh_dot_pullMat hS, smul_dotProduct, smul_eq_mul]

theorem einA_pair (hS : S.det ≠ 0) (g ζ η) :
    (pullMat S)ᵀ *
      (∑ i, ∑ j, ((Sᵀ *ᵥ ζ) i * (Sᵀ *ᵥ η) j) • einA (pullMat S *ᵥ g) i j) *
      pullMat S =
      |S.det| •
        ((ζ ⬝ᵥ ((mat g)⁻¹ *ᵥ η)) • dewitt g - dewitt g * symGauge η * lorenz g ζ) := by
  rw [sum_einA, mv_dot Sᵀ, transpose_transpose, pullCov_sharp hS]
  apply ext_mulVec
  intro k
  simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, lorenz_pullCov hS, symGauge_pullCov,
    dewitt_pullMat hS, mulVec_sub, mulVec_smul, transpose_pull_weigh hS]
  rw [smul_sub, smul_comm _ |S.det|]

theorem einA_pull (hS : S.det ≠ 0) (g a b) :
    (pullMat S)ᵀ *
      (∑ i, ∑ j, (S a i * S b j) • einA (pullMat S *ᵥ g) i j) *
      pullMat S = |S.det| • einA g a b := by
  have e := einA_pair hS g (Pi.single a 1) (Pi.single b 1)
  simp only [mulVec_single_one, single_dotProduct, one_mul] at e
  exact e

end

/-! ### The Euler expression by Palatini stationarity -/

namespace Palatini
open SmoothBranching.EAlg.Palatini

variable {g : X → G} {x : X}

theorem dens_C2 {u} (hu : (mat u).det ≠ 0) : ContDiffAt ℝ 2 dens u :=
  dens_cd contDiffAt_id hu

theorem fdens_diff {u} (hu : (mat u).det ≠ 0) : DifferentiableAt ℝ (fderiv ℝ dens) u :=
  ((dens_C2 hu).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)

theorem gamma_diff {z : Jet1 G} (h : (mat z.1).det ≠ 0) : DifferentiableAt ℝ gamma z :=
  (gamma_cd (n := 1) contDiffAt_id h).differentiableAt (by decide)

theorem sliceL_apply (T : Conn ℝ) (i) : sliceL i T = slice T i := rfl

/-- Compute the zeroth momentum by varying just the metric slot. -/
theorem moms_fst_gamma {z : Jet1 G} (h : (mat z.1).det ≠ 0) (lam k) :
    (moms lam z).1 ⬝ᵥ k =
      (∑ i, fderiv ℝ (fderiv ℝ dens) z.1 k (z.2 i) ⬝ᵥ slice (gamma z) i) +
      fderiv ℝ dens z.1 k ⬝ᵥ quad (gamma z) (gamma z) + lam * (dens z.1 ⬝ᵥ k) := by
  have vg := Varies.line z.1 k
  have vz := vg.prodMk (Varies.const z.2)
  have va := vz.map (gamma_diff (z := z) h)
  have vh := vg.map ((dens_C2 h).differentiableAt (by decide))
  have vd := vg.map (fdens_diff h)
  have hv := vg.map (dvol_diff h)
  have vb := (va.clm quadL).clm_apply va
  simp only [quadL_apply] at vb
  have ve := ((Varies.sum fun i => (vd.apply_const (z.2 i)).dot (va.clm (sliceL i))).add
    (vh.dot vb)).add (hv.const_mul (2 * lam))
  have hl : DifferentiableAt ℝ (lag lam) z :=
    (lag_cd (n := 1) contDiffAt_const contDiffAt_id h).differentiableAt (by decide)
  have e := (vz.map hl).unique (ve.congr (by
    filter_upwards [eventually_det_ne vg.tendsto h] with t ht
    exact (lag_palatini (g := (_, z.2)) ht lam).symm))
  simp only [Prod.mk.eta, sliceL_apply, Finset.sum_add_distrib, fderiv_dvol h, dotProduct_add,
    fderiv_lag (z := z) h, dotJ, Pi.zero_apply, dotProduct_zero, Finset.sum_const_zero,
    add_zero] at e
  rw [e, quad_symm (fderiv ℝ gamma z _), ← two_mul, stationary (g := z) h]
  ring

/-- Divergence of the first momentum. Its density Hessian term will cancel
that of the zeroth momentum by Schwarz. -/
theorem pd_moms_snd (hg : ContDiffAt ℝ 2 g x) (h : (mat (g x)).det ≠ 0) (lam i k) :
    pd i (fun y => (moms lam (j1 g y)).2 i) x ⬝ᵥ k =
      fderiv ℝ (fderiv ℝ dens) (g x) k ((j1 g x).2 i) ⬝ᵥ slice (gamma (j1 g x)) i +
      fderiv ℝ dens (g x) k ⬝ᵥ pd i (fun y => slice (gamma (j1 g y)) i) x := by
  have hd := hg.differentiableAt (by decide)
  have hm : DifferentiableAt ℝ (fun y => moms lam (j1 g y)) x :=
    ((moms_cd (x := j1 g x) (n := 1) contDiffAt_const contDiffAt_id h).differentiableAt
      (by decide)).comp x (j1_diff hg)
  have ha : DifferentiableAt ℝ (fun y => slice (gamma (j1 g y)) i) x :=
    (sliceL i).differentiableAt.comp x ((gamma_diff (z := j1 g x) h).comp x (j1_diff hg))
  have v := Varies.line x (Pi.single i 1)
  have vm := v.map (differentiableAt_pi.mp hm.snd i)
  have vd := (((v.map hd).map (fdens_diff h)).apply_const k).dot (v.map ha)
  have vl := (Varies.const k).dot vm
  simp only [zero_dotProduct, zero_add] at vl
  rw [(dens_C2 h).isSymmSndFDerivAt (by simp) k, dotProduct_comm]
  apply vl.unique (vd.congr ?_)
  filter_upwards [eventually_det_ne (v.map hd).tendsto h] with t ht
  exact (moms_snd_dot (g := j1 g _) ht ..).symm

theorem ein_dot (hg : ContDiffAt ℝ 2 g x) (h : (mat (g x)).det ≠ 0) (lam k) :
    ein lam (j2 g x) ⬝ᵥ k =
      -(fderiv ℝ dens (g x) k ⬝ᵥ ten (Coord.ricci (fun y => mat (g y)) x)) +
      lam * (dens (g x) ⬝ᵥ k) := by
  have hr : ten (Coord.ricci (fun y => mat (g y)) x) =
      (∑ i, pd i (fun y => slice (gamma (j1 g y)) i) x) -
      quad (gamma (j1 g x)) (gamma (j1 g x)) := by
    apply ten_ext
    intro i j
    rw [ten_ix, mul_comm, ← div_eq_mul_inv, ricci hg h, Pi.sub_apply, Finset.sum_apply]
  rw [ein_divJ hg h, divJ, sub_dotProduct, moms_fst_gamma (z := j1 g x) h, hr, dotProduct_sub,
    sum_dotProduct]
  simp only [pd_moms_snd hg h, Finset.sum_add_distrib, ← dotProduct_sum]
  simp only [j1]
  ring

end Palatini

variable {g k : X → G} {x : X}

theorem rev_metric {u} (h : (mat u).det ≠ 0) : rev u u = -u := by
  rw [rev, tr_self h]
  norm_num
  rw [two_smul ℝ, ← sub_sub, sub_self, zero_sub]

theorem dewitt_metric {u} (h : (mat u).det ≠ 0) :
    dewitt u *ᵥ u = (-1/2 : ℝ) • dens u := by
  rw [dewitt_mulVec, rev_metric h, mulVec_neg, raise_self h, smul_neg, ← neg_smul]
  norm_num

theorem ein_ric (hg : ContDiffAt ℝ 2 g x) (h : (mat (g x)).det ≠ 0) (lam) :
    ein lam (j2 g x) =
      (2 : ℝ) • (dewitt (g x) *ᵥ
        (ten (Coord.ricci (fun y => mat (g y)) x) - lam • g x)) := by
  apply ext_dot
  intro k
  rw [Palatini.ein_dot hg h, fderiv_dens h, mulVec_sub, mulVec_smul, dewitt_metric h]
  simp only [smul_dotProduct, sub_dotProduct, smul_eq_mul]
  rw [mv_dot, (dewitt_sym h).eq, dotProduct_comm k]
  ring

section
variable [CurvatureAPI]

theorem ein_ein (hg : ContDiffAt ℝ 2 g x) (h : (mat (g x)).det ≠ 0) (lam) :
    ein lam (j2 g x) =
      raise (g x) *ᵥ (ten (Coord.einstein (fun y => mat (g y)) x) + lam • g x) := by
  have hs : tr (g x) (ten (Coord.ricci (fun y => mat (g y)) x)) =
      Coord.scalar (fun y => mat (g y)) x := by
    have hm := mat_ten_of_isSymm (mat_isMetricAt hg h).isSymm_ricci
    simp only [tr_eq, Coord.scalar, ← mat_apply, hm]
  rw [ein_ric hg h, dewitt_mulVec, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0),
    sub_eq_add_neg, ← neg_smul, rev_add, rev_smul, rev_metric h, neg_smul_neg,
    rev, hs, Coord.einstein, map_sub, map_smul, ten_mat, div_eq_mul_inv,
    mul_comm _ (2:ℝ)⁻¹]

theorem ein_vac (hg : ContDiffAt ℝ 2 g x) (h : (mat (g x)).det ≠ 0) (lam) :
    ein lam (j2 g x) = 0 ↔ Coord.ricci (fun y => mat (g y)) x = lam • mat (g x) := by
  rw [ein_ric hg h, smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0),
    ← mulVec_zero (dewitt _), (mv_inj (dewitt_det h)).eq_iff, sub_eq_zero,
    ← mat_injective.eq_iff, mat_ten_of_isSymm (mat_isMetricAt hg h).isSymm_ricci,
    map_smul]

end

/-! ### Divergence via mixed tensors

After lowering a slot the connection term costs just that one slot.
We give both the covariant form and the gauge-principal form for the
trace reverse (useful for constraint propagation).
-/

theorem dense_mat (u) : dualMat (dens u) = dvol u • (mat u)⁻¹ := by
  rw [dens, map_smul, dualMat_dualTen_of_isSymm (isSymm_mat u).inv]

section
variable (hg : DifferentiableAt ℝ g x) (h : (mat (g x)).det ≠ 0)
include hg h

theorem mixed_dvg {t : X → G} (ht : DifferentiableAt ℝ t x) (i) :
    (mat (g x) *ᵥ dvg (j1 g x) (j1 t x)) i =
      (∑ a, pd a (fun y => dualMat (t y) * mat (g y)) x a i) - (t x ⬝ᵥ pd i g x) / 2 := by
  have hg' : DifferentiableAt ℝ (fun y => mat (g y)) x := mat.differentiableAt.comp x hg
  have ht' : DifferentiableAt ℝ (fun y => dualMat (t y)) x :=
    dualMat.differentiableAt.comp x ht
  refine (lower_dvg (g := j1 g x) h ..).trans ?_
  simp only [pd_matrix_mul ht' hg', pd_clm_comp mat hg, pd_clm_comp dualMat ht,
    Matrix.add_apply, Matrix.mul_apply, mat_apply, Finset.sum_add_distrib, j1, grad,
    ix_swap i]

theorem dens_map_diff : DifferentiableAt ℝ (fun y => dens (g y)) x :=
  ((Palatini.dens_C2 h).differentiableAt (by decide)).comp x hg

theorem dvg_dense :
    dvg (j1 g x) (j1 (fun y => dens (g y)) x) = 0 := by
  have he : (fun y => dualMat (dens (g y)) * mat (g y)) =ᶠ[𝓝 x] fun y => (dvol ∘ g) y • 1 := by
    filter_upwards [eventually_det_ne hg.continuousAt h] with y hy
    rw [dense_mat, Matrix.smul_mul, inv_mul_mat hy, Function.comp_apply]
  apply mv_inj h
  rw [mulVec_zero]
  funext i
  rw [mixed_dvg hg h (dens_map_diff hg h)]
  simp only [he.pd_eq, pd_smul_const ((dvol_diff h).comp x hg), pd_comp (dvol_diff h) hg,
    fderiv_dvol h, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq' _ i, Finset.mem_univ, ite_true, sub_self, Pi.zero_apply]

theorem div_dense (i) :
    ∑ a, pd a (fun y => dualMat (dens (g y))) x a i =
      -(dvol (g x) * ∑ a, ∑ b, (mat (g x))⁻¹ a b *
        Coord.christ (fun y => mat (g y)) x i a b) := by
  have he := congrFun (dvg_dense hg h) i
  simp only [dvg_apply, chr_j1 hg] at he
  simp only [j1, grad, dense_mat, Matrix.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum, Pi.zero_apply] at he
  simp only [pd_clm_comp dualMat (dens_map_diff hg h)]
  exact eq_neg_of_add_eq_zero_right he

variable (hk : DifferentiableAt ℝ k x)
include hk

def mix (g k : X → G) (x : X) := dualMat (dens (g x)) * mat (k x)

theorem div_mix (i) :
    ∑ a, pd a (mix g k) x a i =
      dvol (g x) *
        ∑ a, ∑ b, (mat (g x))⁻¹ a b *
          (pd a (fun y => mat (k y)) x b i -
            ∑ j, Coord.christ (fun y => mat (g y)) x j a b * mat (k x) j i) := by
  have hk' : DifferentiableAt ℝ (fun y => mat (k y)) x := mat.differentiableAt.comp x hk
  have hd : DifferentiableAt ℝ (fun y => dualMat (dens (g y))) x :=
    dualMat.differentiableAt.comp x (dens_map_diff hg h)
  unfold mix
  simp only [pd_matrix_mul hd hk']
  tensor_linear [div_dense hg h, dense_mat (g x)]

end

theorem mixed_raise {u} (hu : (mat u).det ≠ 0) (k) :
    dualMat (raise u *ᵥ k) * mat u = dualMat (dens u) * mat k := by
  rw [dualMat_raise, dense_mat, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc,
    inv_mul_mat hu, Matrix.mul_one]

theorem conn_cost (hg : DifferentiableAt ℝ g x) (h : (mat (g x)).det ≠ 0) (t i) :
    (t ⬝ᵥ pd i g x) / 2 =
      ∑ a, ∑ j, Coord.christ (fun y => mat (g y)) x j a i *
        (dualMat t * mat (g x)) a j := by
  have he (a b) :
      ∑ j, Coord.christ (fun y => mat (g y)) x j a i * mat (g x) b j =
        (pd a g x (ix i b) + pd i g x (ix a b) - pd b g x (ix a i)) / 2 := by
    simp only [← chr_j1 hg, mul_comm _ (mat (g x) _ _)]
    exact chr_lower (g := j1 g x) h b a i
  conv_lhs => rw [← dualTen_dualMat t, dualTen_dot]
  tensor_linear [he, (isSymm_dualMat t).eq,
    show ∀ a b, pd a g x (ix i b) = pd a g x (ix b i) from fun a b => by rw [ix_swap]]

theorem dvg_raise_eq (hg : DifferentiableAt ℝ g x)
    (hk : DifferentiableAt ℝ k x) (h : (mat (g x)).det ≠ 0) :
    dvg (j1 g x) (j1 (fun y => raise (g y) *ᵥ k y) x) =
      dvol (g x) • ((mat (g x))⁻¹ *ᵥ
        Coord.div (fun y => mat (g y)) (fun y => mat (k y)) x) := by
  have ht : DifferentiableAt ℝ (fun y => raise (g y) *ᵥ k y) x :=
    (((raise_cd (n := 1) contDiffAt_id h).differentiableAt (by decide)).comp x hg).matrix_mulVec hk
  have he : (fun y => dualMat (raise (g y) *ᵥ k y) * mat (g y)) =ᶠ[𝓝 x] mix g k := by
    filter_upwards [eventually_det_ne hg.continuousAt h] with y hy
    exact mixed_raise hy _
  apply mv_inj h
  rw [mulVec_smul, mv_inv h]
  funext i
  rw [mixed_dvg hg h ht, conn_cost hg h]
  simp only [he.pd_eq, mixed_raise h]
  rw [div_mix hg h hk, dense_mat, Pi.smul_apply, Coord.div]
  tensor_linear unfolding [Coord.nabla]

theorem mixed_dewitt {u} (hu : (mat u).det ≠ 0) (k) :
    dualMat ((2 : ℝ) • (dewitt u *ᵥ k)) * mat u =
      dualMat (dens u) * mat k - ((dens u ⬝ᵥ k) / 2) • 1 := by
  rw [dewitt_mulVec, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0), mixed_raise hu, rev,
    map_sub, map_smul, Matrix.mul_sub, dense_mat, Matrix.mul_smul,
    Matrix.smul_mul _ _ (mat u), inv_mul_mat hu, smul_smul, dens_dot]
  rw [mul_comm _ (dvol u), mul_div_assoc]

theorem mixed_dvg_dewitt (hg : DifferentiableAt ℝ g x)
    (hk : DifferentiableAt ℝ k x) (h : (mat (g x)).det ≠ 0) (i) :
    (mat (g x) *ᵥ dvg (j1 g x) (j1 (fun y => (2 : ℝ) • (dewitt (g y) *ᵥ k y)) x)) i =
      (∑ a, pd a (mix g k) x a i) - (dens (g x) ⬝ᵥ pd i k x) / 2 := by
  have hd := dens_map_diff hg h
  have ht : DifferentiableAt ℝ (fun y => (2 : ℝ) • (dewitt (g y) *ᵥ k y)) x :=
    ((((dewitt_cd (n := 1) contDiffAt_id h).differentiableAt
      (by decide)).comp x hg).matrix_mulVec hk).const_smul (2 : ℝ)
  have hm : DifferentiableAt ℝ (mix g k) x :=
    (dualMat.differentiableAt.comp x hd).matrix_mul (mat.differentiableAt.comp x hk)
  let c : M := (2⁻¹ : ℝ) • 1
  have he : (fun y => dualMat ((2 : ℝ) • (dewitt (g y) *ᵥ k y)) * mat (g y)) =ᶠ[𝓝 x]
      fun y => mix g k y - (dens (g y) ⬝ᵥ k y) • c := by
    filter_upwards [eventually_det_ne hg.continuousAt h] with y hy
    rw [mixed_dewitt hy, div_eq_mul_inv, ← smul_smul]
    rfl
  rw [mixed_dvg hg h ht]
  simp only [he.pd_eq, pd_fun_sub hm ((hd.dotProduct hk).smul_const c),
    pd_smul_const (hd.dotProduct hk)]
  simp only [c, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq' _ i, Finset.mem_univ, ite_true]
  rw [pd_dotProduct hd hk,
    pd_fun_comp ((Palatini.dens_C2 h).differentiableAt (by decide)) hg, fderiv_dens h,
    smul_dotProduct, smul_dotProduct, mv_dot, (dewitt_sym h).eq,
    dotProduct_comm (pd i g x)]
  simp only [smul_eq_mul]
  ring

open SmoothBranching.PDE.Ein in
public theorem dvg_dewitt (hg : DifferentiableAt ℝ g x)
    (hk : DifferentiableAt ℝ k x) (h : (mat (g x)).det ≠ 0) :
    dvg (j1 g x) (j1 (fun y => (2 : ℝ) • (dewitt (g y) *ᵥ k y)) x) =
      dvol (g x) • ((mat (g x))⁻¹ *ᵥ
        (gaugePrincipal (mat (g x)) (grad (fun y => mat (k y)) x) -
          mat (k x) *ᵥ contractGamma (mat (g x))
            (fun j => of fun a b => Coord.christ (fun y => mat (g y)) x j a b))) := by
  apply mv_inj h
  rw [mulVec_smul, mv_inv h]
  funext i
  rw [mixed_dvg_dewitt hg hk h, div_mix hg h hk, dens_dot, tr_eq]
  have he (a b) : pd i k x (ix a b) = pd i (fun y => mat (k y)) x a b := by
    rw [pd_clm_comp mat hk]; rfl
  simp only [he]
  tensor_linear unfolding [gaugePrincipal, contractGamma, grad] [(isSymm_mat (k x)).eq]

/-! ### Bianchi identities -/

theorem dvg_ein_eq [CurvatureAPI] (hg : ContDiffAt ℝ 3 g x)
    (h : (mat (g x)).det ≠ 0) (lam) :
    dvg (j1 g x) (j1 (fun y => ein lam (j2 g y)) x) = 0 := by
  let e := Coord.einstein (fun y => mat (g y))
  let t := fun y => ten (e y)
  have hd := hg.differentiableAt (by decide)
  have hm := mat_isMetricAt hg h
  have hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g y ∧ (mat (g y)).det ≠ 0 :=
    ((hg.of_le (m := 2) (by decide)).eventually (by decide)).and
      (eventually_det_ne hd.continuousAt h)
  have ht : DifferentiableAt ℝ t x :=
    ten.differentiableAt.comp x ((hm.einstein_contDiffAt (s := 1)
      (by decide)).differentiableAt (by decide))
  have hm' : (fun y => mat (t y)) =ᶠ[𝓝 x] e := by
    filter_upwards [hs] with y hy
    exact mat_ten_of_isSymm ((mat_isMetricAt hy.1 hy.2).isSymm_ricci.sub ((isSymm_mat _).smul _))
  have he : (fun y => ein lam (j2 g y)) =ᶠ[𝓝 x]
      (fun y => raise (g y) *ᵥ t y) + lam • (fun y => dens (g y)) := by
    filter_upwards [hs] with y hy
    rw [ein_ein hy.1 hy.2, mulVec_add, mulVec_smul, raise_self hy.2]
    rfl
  have hu := ((raise_cd hg h).differentiableAt (by decide)).matrix_mulVec ht
  have hb := (Coord.div_congr .rfl hm').trans hm.div_einstein
  rw [j1_congr he, j1_line hu (dens_map_diff hd h), dvg_add, dvg_smul,
    dvg_dense hd h, smul_zero, add_zero, dvg_raise_eq hd ht h, hb, mulVec_zero, smul_zero]

theorem Varies.dvg_rule {g t : ℝ → Jet1 G} {u v p w}
    (hg : Varies g u v) (ht : Varies t p w) (h : (mat u.1).det ≠ 0) :
    Varies (fun r => dvg (g r) (t r)) (dvg u p)
      (dvg u w + fderiv ℝ chr u v *ᵥ p.1) := by
  have vc := hg.map ((chr_cd (x := u) (n := 1) contDiffAt_id h).differentiableAt (by decide))
  have vs := Varies.sum fun i => (Varies.const (q i)).mv (ht.snd.apply i)
  refine ((vc.mv ht.fst).add vs).change_deriv ?_
  simp only [id_eq, zero_mulVec, zero_add, dvg]
  rw [add_assoc, add_comm]

theorem dvg_ein_var [CurvatureAPI] (hg : ContDiffAt ℝ 3 g x)
    (hk : ContDiffAt ℝ 3 k x) (h : (mat (g x)).det ≠ 0) (lam) :
    dvg (j1 g x) (j1 (fun y => fderiv ℝ (ein lam) (j2 g y) (j2 k y)) x) +
      fderiv ℝ chr (j1 g x) (j1 k x) *ᵥ ein lam (j2 g x) = 0 := by
  let p := fun r : ℝ => g + r • k
  have hp (r) : ContDiffAt ℝ 3 (p r) x := hg.add (hk.const_smul r)
  have hd {f : X → G} (hf : ContDiffAt ℝ 3 f x) : DifferentiableAt ℝ (j2 f) x :=
    (j2_cd hf (m := 1) (by decide)).differentiableAt (by decide)
  have vp : Varies (fun r => j1 (j2 (p r)) x) (j1 (j2 g) x) (j1 (j2 k) x) := by
    apply Varies.j1_line_of_eventuallyEq (hd hg) (hd hk)
    intro r
    filter_upwards [hg.eventually (by decide), hk.eventually (by decide)] with y hy hz
    exact j2_line (hy.of_le (by decide)) (hz.of_le (by decide)) r
  have ha : ContDiffAt ℝ 2 (ein lam) (j2 g x) := ein_cd contDiffAt_const contDiffAt_id h
  have vv := vp.fst.fst.dvg_rule
    (vp.j1_map (.of_forall fun r => hd (hp r)) (hd hg) (hd hk) ha) h
  apply vv.unique ((Varies.const 0).congr ?_)
  filter_upwards [eventually_det_ne vp.fst.fst.fst.tendsto h] with r hr
  exact (dvg_ein_eq (hp r) hr lam).symm

theorem var_ein_lie [CurvatureAPI] [Coord.KillingAPI] (hg : ContDiffAt ℝ 4 g x)
    {v} (hv : ContDiffAt ℝ 4 v x) (h : (mat (g x)).det ≠ 0)
    {lam} (he : ∀ᶠ y in 𝓝 x, ein lam (j2 g y) = 0) :
    fderiv ℝ (ein lam) (j2 g x) (j2 (fun y => lie (j1 g y) (j1 v y)) x) = 0 := by
  let m := fun y => mat (g y)
  let k := fun y => lie (j1 g y) (j1 v y)
  have hg2 := hg.of_le (m := 2) (by decide)
  have hk : ContDiffAt ℝ 2 k x :=
    lie_cd (j1_cd hg (by decide)) (j1_cd hv (by decide))
  have hs : Coord.ricci m =ᶠ[𝓝 x] lam • m := by
    filter_upwards [hg2.eventually (by decide), eventually_det_ne hg.continuousAt h,
      he] with y hy hn hy'
    exact (ein_vac hy hn _).mp hy'
  have ht : (fun y => mat (k y)) =ᶠ[𝓝 x] Coord.lieDeriv v m := by
    filter_upwards [hg.eventually (by decide)] with y hy
    exact lie_j1 (hy.differentiableAt (by decide)) v
  have hi : Coord.lieDeriv v (Coord.ricci m) x = lam • mat (k x) := by
    rw [ht.eq_of_nhds, Coord.lieDeriv, Coord.lieDeriv,
      hs.eq_of_nhds, hs.fderiv_eq, fderiv_const_smul_field, Pi.smul_apply,
      Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
      _root_.smul_apply, ← smul_add]
  let p := fun r : ℝ => g + r • k
  have vp : Varies (fun r => j2 (p r) x) (j2 g x) (j2 k x) :=
    (Varies.line _ _).congr (.of_forall fun r => (j2_line hg2 hk r).symm)
  have vg : Varies (fun r => p r x) (g x) (k x) := vp.fst.fst
  have vr : Varies (fun r => Coord.ricci (fun y => mat (p r y)) x)
      (lam • mat (g x)) (lam • mat (k x)) := by
    rw [← hi]
    have vv : Varies (fun r => Coord.ricci (m + r • Coord.lieDeriv v m) x)
        (lam • mat (g x)) (Coord.lieDeriv v (Coord.ricci m) x) :=
      ⟨by rw [zero_smul, add_zero]; exact hs.eq_of_nhds,
        Coord.KillingAPI.infinitesimalRicci (mat_isMetricAt hg h) hv⟩
    apply vv.congr (.of_forall fun r => Coord.ricci_congr ?_)
    filter_upwards [ht] with y hy
    simp only [p, m, Pi.add_apply, Pi.smul_apply, map_add, map_smul, hy]
  have vd := vg.map ((dewitt_cd (n := 1) contDiffAt_id h).differentiableAt (by decide))
  have va := (vd.mv ((vr.clm ten).sub (vg.const_smul lam))).const_smul 2
  simp only [map_smul, ten_mat, sub_self, mulVec_zero, add_zero, smul_zero] at va
  have he' : DifferentiableAt ℝ (ein lam) (j2 g x) :=
    (ein_cd (n := 1) (x := j2 g x) contDiffAt_const contDiffAt_id h).differentiableAt (by decide)
  apply (vp.map he').unique (va.congr ?_)
  filter_upwards [eventually_det_ne vg.tendsto h] with r hr
  have hp : ContDiffAt ℝ 2 (p r) x := hg2.add (hk.const_smul r)
  exact (ein_ric hp hr lam).symm

public theorem makeGeometryAPI [CurvatureAPI] [Coord.KillingAPI] : GeometryAPI where
  einA_pullMat hs u _ := einA_pull hs u
  ein_ricci := ein_ric
  ein_einstein := ein_ein
  ein_zero := ein_vac
  dvg_raise := dvg_raise_eq
  dvg_ein := dvg_ein_eq
  dvg_fderiv_ein := dvg_ein_var
  fderiv_ein_lie := var_ein_lie

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.EAlg.makeGeometryAPI

end Euler

/-! ## Varying jets to second order -/

namespace Varies
open SmoothBranching.EAlg.Varies

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : X → E} {A : E → F} {x : X}

public theorem post_line (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x)
    (ha : ContDiffAt ℝ 2 A (p x)) :
    Varies (fun r => j1 (A ∘ (p + r • q)) x)
      (j1 (A ∘ p) x)
      (j1 (fun y => fderiv ℝ A (p y) (q y)) x) :=
  (j1_line_of_eventuallyEq hp hq (fun _ => .rfl)).j1_map
    (.of_forall fun _ => hp.add (hq.const_smul _)) hp hq ha

def D₁ (A : E → F) (j : Ix) (z : Jet1 E) : F := fderiv ℝ A z.1 (z.2 j)

theorem D₁_cd (j) {z : Jet1 E} (ha : ContDiffAt ℝ 3 A z.1) :
    ContDiffAt ℝ 2 (D₁ A j) z :=
  ((ha.fderiv_right le_rfl).fun_comp _ contDiffAt_fst).clm_apply
    ((contDiffAt_pi.mp contDiffAt_snd) _)

theorem D₁_pd (hp : DifferentiableAt ℝ p x) (ha : ContDiffAt ℝ 3 A (p x)) (j) :
    D₁ A j (j1 p x) = pd j (A ∘ p) x :=
  (pd_comp (ha.differentiableAt (by decide)) hp).symm

theorem fderiv_D₁ (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x)
    (ha : ContDiffAt ℝ 3 A (p x)) (j) :
    fderiv ℝ (D₁ A j) (j1 p x) (j1 q x) =
      pd j (fun y => fderiv ℝ A (p y) (q y)) x := by
  have l := Varies.line (j1 p x) (j1 q x)
  have h := post_line hp hq (ha.of_le (by decide))
  refine (l.map ((D₁_cd j ha).differentiableAt (by decide))).unique
    ((h.snd.apply j).congr ?_)
  filter_upwards [l.fst.tendsto.eventually (ha.eventually (by decide))] with r hr
  rw [← j1_line hp hq r]
  exact (D₁_pd (hp.add (hq.const_smul _)) hr j).symm

theorem post_pd (hp : ContDiffAt ℝ 2 p x) (hq : ContDiffAt ℝ 2 q x)
    (ha : ContDiffAt ℝ 3 A (p x)) (j) :
    Varies (fun r => j1 (pd j (A ∘ (p + r • q))) x)
      (j1 (pd j (A ∘ p)) x)
      (j1 (pd j (fun y => fderiv ℝ A (p y) (q y))) x) := by
  have hp' := hp.eventually (by decide)
  have hq' := hq.eventually (by decide)
  have ha' := hp.continuousAt.tendsto.eventually (ha.eventually (by decide))
  have h1 : D₁ A j ∘ j1 p =ᶠ[𝓝 x] pd j (A ∘ p) := by
    filter_upwards [hp', ha'] with y hy h
    exact D₁_pd (hy.differentiableAt (by decide)) h j
  have h2 : (fun y => fderiv ℝ (D₁ A j) (j1 p y) (j1 q y)) =ᶠ[𝓝 x]
      pd j (fun y => fderiv ℝ A (p y) (q y)) := by
    filter_upwards [hp', hq', ha'] with y hy hy' h
    exact fderiv_D₁ (hy.differentiableAt (by decide)) (hy'.differentiableAt (by decide)) h j
  rw [← j1_congr h1, ← j1_congr h2]
  refine (post_line (j1_diff hp) (j1_diff hq) (D₁_cd j ha)).congr ?_
  filter_upwards [(Varies.line (p x) (q x)).tendsto.eventually (ha.eventually (by decide))] with r hr
  change ContDiffAt ℝ 3 A ((p + r • q) x) at hr
  refine j1_congr ?_
  filter_upwards [hp', hq', (hp.continuousAt.add (hq.continuousAt.const_smul r)).tendsto.eventually
    (hr.eventually (by decide))] with y hy hy' h
  have hp := hy.differentiableAt (by decide)
  have hq := hy'.differentiableAt (by decide)
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply]
  rw [← j1_line hp hq]
  exact D₁_pd (hp.add (hq.const_smul _)) h j

public theorem j2_post (hp : ContDiffAt ℝ 2 p x) (hq : ContDiffAt ℝ 2 q x)
    (ha : ContDiffAt ℝ 3 A (p x)) :
    Varies (fun r => j2 (A ∘ (p + r • q)) x)
      (j2 (A ∘ p) x)
      (j2 (fun y => fderiv ℝ A (p y) (q y)) x) := by
  have h := post_line (hp.differentiableAt (by decide)) (hq.differentiableAt (by decide))
    (ha.of_le (by decide))
  unfold j2
  exact h.prodMk (Varies.pi fun i => Varies.pi fun j => (post_pd hp hq ha j).snd.apply i)

end Varies

/-! ### Covariance of the reduced gauge -/

namespace Reduced

namespace Chart

open SmoothBranching.PDE.Ein

variable {φ ψ : X → X} {x : X}

theorem jac_diff (hf : ContDiffAt ℝ 2 φ x) : DifferentiableAt ℝ (jacmat φ) x :=
  (hf.jacmat (r := 1) (by decide)).differentiableAt (by decide)

theorem pd_jac (hf : ContDiffAt ℝ 2 φ x) (a i j) :
    pd i (jacmat φ) x a j = hess φ x i j a := by
  have hh := (hf.pd j (m := 1) (by decide)).differentiableAt (by decide)
  simp only [← pd_matrix_elem (jac_diff hf), jacmat_apply, pd_apply hh, hess]

theorem hess_comp (hf : ContDiffAt ℝ 2 φ x) (hg : ContDiffAt ℝ 2 ψ (φ x)) (i j a) :
    hess (ψ ∘ φ) x i j a = (∑ b, jacmat ψ (φ x) a b * hess φ x i j b) +
      ∑ b, ∑ c, hess ψ (φ x) b c a * jacmat φ x b i * jacmat φ x c j := by
  have he : jacmat (ψ ∘ φ) =ᶠ[𝓝 x] fun y => (jacmat ψ ∘ φ) y * jacmat φ y := by
    filter_upwards [hf.eventually (by decide),
      hf.continuousAt.eventually (hg.eventually (by decide))] with y hy hz
    exact jacmat_comp (hz.differentiableAt (by decide)) (hy.differentiableAt (by decide))
  have hd := hf.differentiableAt (by decide)
  rw [← pd_jac (hg.comp x hf), he.pd_eq,
    pd_matrix_mul ((jac_diff hg).comp x hd) (jac_diff hf),
    pd_comp (jac_diff hg) hd, fderiv_apply_eq_sum_pd, Function.comp_apply]
  tensor_linear [pd_jac hf, pd_jac hg, jacmat_apply φ x]

variable {R S : M}

theorem pullS_last (R : M) (H s k) :
    (pullS R H s).2.2 k = ∑ b, R⁻¹ k b • (Rᵀ * s.2.2 b * R + of (fun i j => H i j b)) := rfl

theorem comp_last {F H K : Hess X} (hs : S.det ≠ 0)
    (hk : ∀ i j a, K i j a = (∑ b, S a b * F i j b) +
      ∑ b, ∑ c, H b c a * R b i * R c j) (s k) :
    (pullS R F (pullS S H s)).2.2 k = (pullS (S * R) K s).2.2 k := by
  simp only [pullS_last, Matrix.mul_inv_rev]
  tensor_linear [hk, inv_mul_mat hs]

theorem pullS_comp {F H K : Hess X} (hs : S.det ≠ 0)
    (hk : ∀ i j a, K i j a = (∑ b, S a b * F i j b) +
      ∑ b, ∑ c, H b c a * R b i * R c j) (s) :
    pullS R F (pullS S H s) = pullS (S * R) K s := by
  refine Prod.ext ?_ (Prod.ext ?_ (funext (comp_last hs hk s)))
  · simp only [pullS, mulVec_mulVec, transpose_mul]
  · simp only [pullS, det_mul, abs_mul, Real.sqrt_mul (abs_nonneg _), Matrix.mul_inv_rev,
      mulVec_smul, smul_smul, mulVec_mulVec]
    rw [mul_comm]

theorem compose (hf : ContDiffAt ℝ 2 φ x) (hg : ContDiffAt ℝ 2 ψ (φ x))
    (hd' : (jacmat ψ (φ x)).det ≠ 0) (s) :
    pullSettings φ (pullSettings ψ s) x = pullSettings (ψ ∘ φ) s x := by
  unfold pullSettings
  rw [jacmat_comp (hg.differentiableAt (by decide)) (hf.differentiableAt (by decide))]
  exact pullS_comp hd' (hess_comp hf hg) _

/-- The damping field uses a half-density factor in this representation. -/
public theorem damping_pull (h : R.det ≠ 0) (H s g) :
    R *ᵥ damping (pullS R H s) (pull g R) = damping s g := by
  have hz : Real.sqrt |R.det| ≠ 0 := Real.sqrt_ne_zero'.mpr (abs_pos.mpr h)
  simp only [damping, det_pull, abs_mul, abs_of_nonneg (sq_nonneg R.det),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_mul (abs_nonneg _),
    pullS, mulVec_smul, mv_inv h]
  rw [smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hz, mul_one]

theorem background_push (h : R.det ≠ 0) (H s a i j) :
    ∑ b, R a b * background (pullS R H s) b i j =
      (Rᵀ * background s a * R) i j + (H i j a + H j i a) / 2 := by
  simp only [background, symmMat_apply, pullS_last]
  tensor_linear [mul_inv_mat h]

def streak (g R : M) (H : Hess X) : X :=
  fun a => ∑ i, ∑ j, (pull g R)⁻¹ i j * H i j a

theorem background_trace (h : R.det ≠ 0) (H s) {g : M} (hg : g.IsSymm) :
    R *ᵥ contractGamma (pull g R) (background (pullS R H s)) =
      contractGamma g (background s) + streak g R H := by
  have hs : (pull g R).IsSymm := hg.pull R
  tensor_linear unfolding [contractGamma, streak] [background_push h H s,
    push_inv_pull g h, hs.inv.eq]

section
variable [CurvatureAPI] {g : X → M}

theorem ch_push (hf : ContDiffAt ℝ 2 φ x) (h : (jacmat φ x).det ≠ 0)
    (hg : Coord.IsMetricAt 1 g (φ x)) (a i j) :
    ∑ b, jacmat φ x a b * Coord.christ (Coord.pullback φ g) x b i j =
      ((jacmat φ x)ᵀ * of (Coord.christ g (φ x) a) * jacmat φ x) i j + hess φ x i j a := by
  have he := congrFun (hg.christApply_pullback hf h (Pi.single i 1) (Pi.single j 1)) a
  have he' (b) : Pi.single b (1 : ℝ) = (1 : M).col b := by
    funext c; rw [col_apply, one_apply, Pi.single_apply]
  simp only [mulVec_single_one, Pi.add_apply, col_apply] at he
  rw [← pd, pd_jac hf, he', he'] at he
  tensor_linear unfolding [Coord.christApply] [he]

theorem principal_pull (hf : ContDiffAt ℝ 2 φ x) (h : (jacmat φ x).det ≠ 0)
    (hg : Coord.IsMetricAt 1 g (φ x)) :
    gaugePrincipal (Coord.pullback φ g x) (grad (Coord.pullback φ g) x) =
      (jacmat φ x)ᵀ *ᵥ (gaugePrincipal (g (φ x)) (grad g (φ x)) +
        g (φ x) *ᵥ streak (g (φ x)) (jacmat φ x) (hess φ x)) := by
  have hm := hg.pullback hf h
  rw [gaugePrincipal_eq hm.isSymm hm.det_ne, gaugePrincipal_eq hg.isSymm hg.det_ne]
  change pull (g (φ x)) (jacmat φ x) *ᵥ contractGamma (pull (g (φ x)) (jacmat φ x)) _ = _
  rw [pull_mulVec, ← mulVec_add]
  refine congrArg ((jacmat φ x)ᵀ *ᵥ g (φ x) *ᵥ ·) ?_
  tensor_linear unfolding [contractGamma, streak] [ch_push hf h hg, push_inv_pull (g (φ x)) h]

theorem gauge_pull (hf : ContDiffAt ℝ 2 φ x) (h : (jacmat φ x).det ≠ 0)
    (hg : Coord.IsMetricAt 1 g (φ x)) (s) :
    PDE.Ein.C (pullSettings φ s) (Coord.pullback φ g) x =
      (jacmat φ x)ᵀ *ᵥ PDE.Ein.C s g (φ x) := by
  unfold PDE.Ein.C gauge gaugeBase pullSettings
  rw [principal_pull hf h hg]
  have ht : ∀ R H s, (pullS R H s).1 = Rᵀ *ᵥ s.1 := fun _ _ _ => rfl
  rw [ht, Coord.pullback, pull_mulVec, mulVec_add (jacmat φ x),
    background_trace h _ _ hg.isSymm, damping_pull h]
  simp only [mulVec_add, mulVec_sub]
  abel

end

theorem feedCol_apply (s g k i j) :
    feedCol s g k i j =
      background s k i j + ((g *ᵥ damping s g) i * (1 : M) j k +
        (g *ᵥ damping s g) j * (1 : M) i k -
        (g i j + g j i) * damping s g k / 2) / 2 := by
  simp only [feedCol, symmMat_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    transpose_apply, of_apply, one_apply, Pi.single_apply]
  ring

/-- The columns of the feedback transform just like another connection. -/
theorem col_push (h : R.det ≠ 0) (H s g a i j) :
    ∑ b, R a b * feedCol (pullS R H s) (pull g R) b i j =
      (Rᵀ * feedCol s g a * R) i j + (H i j a + H j i a) / 2 := by
  tensor_linear unfolding [pull]
    [feedCol_apply (pullS R H s) (pull g R), feedCol_apply s g, damping_pull h H s g,
      background_push h H s]

theorem correction (hf : ContDiffAt ℝ 2 φ x) (hd : (jacmat φ x).det ≠ 0)
    (g : M) {c : X → X} (hc : DifferentiableAt ℝ c (φ x)) (s) :
    let J := jacmat φ x
    let c' := fun y => (jacmat φ y)ᵀ *ᵥ c (φ y)
    symGrad (grad c' x) - feed (pullS J (hess φ x) s) (pull g J) (c' x) =
      pull (symGrad (grad c (φ x)) - feed s g (c (φ x))) J := by
  dsimp only
  have hp (i) : grad (fun y => (jacmat φ y)ᵀ *ᵥ c (φ y)) x i =
      (pd i (jacmat φ) x)ᵀ *ᵥ c (φ x) +
        (jacmat φ x)ᵀ *ᵥ ∑ k, pd i φ x k • pd k c (φ x) := by
    have h := hf.differentiableAt (by decide)
    change pd i (fun y => _ *ᵥ (c ∘ φ) y) x = _
    rw [pd_matrix_mulVec (jac_diff hf).matrix_transpose (hc.comp x h),
      pd_matrix_transpose (jac_diff hf), pd_comp hc h, fderiv_apply_eq_sum_pd, Function.comp_apply]
  simp only [symGrad, symmMat_apply]
  tensor_linear unfolding [grad, feed, pull]
    [hp, pd_jac hf, col_push hd (hess φ x) s g, jacmat_apply φ x => [1]]

theorem wave_pull [CurvatureAPI] [Reduction] (hf : ContDiffAt ℝ 3 φ x)
    (hd : (jacmat φ x).det ≠ 0)
    {g} (hg : Coord.IsMetricAt 2 g (φ x))
    {s} (hs : ContDiffAt ℝ 1 s (φ x)) (Λ) :
    FΛ Λ (pullSettings φ s) (Coord.pullback φ g) x =
      pull (FΛ Λ s g (φ x)) (jacmat φ x) := by
  have hj := hf.jacmat (r := 1) (by decide)
  have hf2 := hf.of_le (m := 2) (by decide)
  have hs' : ContDiffAt ℝ 1 (pullSettings φ s) x :=
    pullS_cd hj (hess_cd hf (by decide)) (hs.comp x (hf.of_le (by decide))) hd
  have hc : PDE.Ein.C (pullSettings φ s) (Coord.pullback φ g) =ᶠ[𝓝 x]
      fun y => (jacmat φ y)ᵀ *ᵥ PDE.Ein.C s g (φ y) := by
    filter_upwards [hf2.eventually (by decide), hj.matrix_det.continuousAt.eventually_ne hd,
      hf.continuousAt.eventually (hg.eventually (by decide))] with y hy hn hm
    exact gauge_pull hy hn (hm.of_le (by decide)) s
  have hc' := (C_regular hs hg.contDiffAt hg.det_ne).differentiableAt (by decide)
  have he := ricci_sub_eq Λ hs' (hg.pullback hf hd)
  rw [hc.eq_of_nhds, grad_congr hc, hg.ricci_pullback hf hd, Coord.pullback, Coord.pullback,
    ← smul_pull, ← sub_pull, ricci_sub_eq Λ hs hg, ricExpr, ricExpr] at he
  rw [sub_pull, smul_pull, ← correction hf2 hd _ hc', pullSettings,
    sub_right_inj] at he
  exact smul_right_injective _ (by norm_num : (1 : ℝ) / 2 ≠ 0) he.symm

/-! ### Gauge after infinitesimal diffeomorphism

First vary the pulled metric; covariance of the principal gauge yields a
wave operator on the generating vector field. The variation of the gauge
prescription is purely algebraic. Match variations to the scale-chart
variables used by `J`: the gauge is independent of constant scale.
-/

section
variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
  {A : ℝ → Matrix m n ℝ} {p q}

public theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Varies.matmul (ha : Varies A p q)
    {B : ℝ → Matrix n k ℝ} {v w} (hb : Varies B v w) :
    Varies (fun r => A r * B r) (p * v) (q * v + p * w) :=
  ha.bilin hb isBoundedBilinearMap_matrix_mul

public theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Varies.transp (ha : Varies A p q) :
    Varies (fun r => (A r)ᵀ) pᵀ qᵀ :=
  ha.clm (transposeLinearEquiv m n ℝ ℝ).toLinearMap.toContinuousLinearMap

end

variable {g : X → G} {v : X → X} {s : X → Settings}

def mv (v : X → X) (r : ℝ) : X → X := id + r • v

theorem jac_mv (hv : DifferentiableAt ℝ v x) (r) :
    jacmat (mv v r) x = 1 + r • jacmat v x := by
  rw [← jacmat_id (z := x)]
  ext i j
  simp only [jacmat_apply, Matrix.add_apply, Matrix.smul_apply, mv]
  rw [pd_add differentiableAt_id (hv.const_smul r), pd_const_smul]; rfl

theorem pull_var {m : X → M} (hm : ContDiffAt ℝ 2 m x) (hv : ContDiffAt ℝ 2 v x) :
    Varies (fun r => j1 (Coord.pullback (mv v r) m) x)
      (j1 m x) (j1 (Coord.lieDeriv v m) x) := by
  let p := fun y : X => (y, (1 : M))
  let q := fun y => (v y, jacmat v y)
  let A := fun z : X × M => z.2ᵀ * m z.1 * z.2
  have ha : ContDiffAt ℝ 2 A (p x) :=
    (contDiffAt_snd.matrix_transpose.matrix_mul (hm.comp (p x) contDiffAt_fst)).matrix_mul
      contDiffAt_snd
  have hp : DifferentiableAt ℝ p x := differentiableAt_id.prodMk (differentiableAt_const _)
  have hq : DifferentiableAt ℝ q x := (hv.differentiableAt (by decide)).prodMk (jac_diff hv)
  have he : (fun y => fderiv ℝ A (p y) (q y)) =ᶠ[𝓝 x] Coord.lieDeriv v m := by
    filter_upwards [hm.eventually (by decide), hp.continuousAt.eventually
      (ha.eventually (by decide))] with y hy hz
    have w := Varies.line (p y) (q y)
    have wa := (w.snd.transp.matmul (w.fst.map (hy.differentiableAt (by decide)))).matmul w.snd
    rw [(w.map (hz.differentiableAt (by decide))).unique wa]
    simp only [p, q, transpose_one, Matrix.one_mul, Matrix.mul_one, Coord.lieDeriv]
    rw [add_comm _ (fderiv ℝ m y _), add_assoc]
  have he0 : A ∘ p = m := funext fun _ => pull_one _
  have w := Varies.post_line hp hq ha
  rw [he0, j1_congr he] at w
  apply w.congr (.of_forall fun r => j1_congr ?_)
  filter_upwards [hv.eventually (by decide)] with y hy
  rw [Coord.pullback, jac_mv (hy.differentiableAt (by decide))]
  rfl

theorem hess_mv (hv : ContDiffAt ℝ 2 v x) (r) :
    hess (mv v r) x = r • hess v x := by
  have hi : hess id x = (0 : Hess X) := by
    unfold hess
    simp only [show ∀ j, pd j (id : X → X) = fun _ => Pi.single j 1 from
      fun _ => funext fun _ => pd_id, pd_const]
    rfl
  change (j2 (id + r • v) x).2 = _
  rw [j2_line contDiffAt_id hv]
  change hess id x + r • hess v x = _
  rw [hi, zero_add]

/-- Hessian sees only the first variation. -/
theorem streak_var {m : X → M} (hm : Coord.IsMetricAt 2 m x) (hv : ContDiffAt ℝ 2 v x) :
    Varies (fun r => streak (m (mv v r x)) (jacmat (mv v r) x) (hess (mv v r) x)) 0
      (boxJet (m x)⁻¹ (hess v x)) := by
  have wa := (pull_var hm.contDiffAt hv).fst.minv hm.det_ne
  simp only [j1, Coord.pullback] at wa
  have wh : Varies (fun r => hess (mv v r) x) 0 (hess v x) :=
    (Varies.line _ _).congr (.of_forall fun r => (zero_add _).trans (hess_mv hv r).symm)
  have w := Varies.sum fun i => Varies.sum fun j =>
    (wa.entry i j).smul ((wh.apply i).apply j)
  simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, zero_add] at w
  apply w.congr (.of_forall fun r => ?_)
  funext a
  simp only [streak, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

def pc (z : Jet1 M) := gaugePrincipal z.1 z.2

theorem pc_diff {z : Jet1 M} (h : z.1.det ≠ 0) : DifferentiableAt ℝ pc z :=
  (gaugePrincipal_cd (k := 1) contDiffAt_fst contDiffAt_snd h).differentiableAt (by decide)

theorem pc_lie [CurvatureAPI] {m : X → M} (hm : Coord.IsMetricAt 2 m x)
    (hv : ContDiffAt ℝ 2 v x) :
    fderiv ℝ pc (j1 m x) (j1 (Coord.lieDeriv v m) x) =
      (jacmat v x)ᵀ *ᵥ pc (j1 m x) +
      (fderiv ℝ (pc ∘ j1 m) x (v x) + m x *ᵥ boxJet (m x)⁻¹ (hess v x)) := by
  have w : Varies (fun r => mv v r x) x (v x) := Varies.line _ _
  have wj : Varies (fun r => jacmat (mv v r) x) 1 (jacmat v x) :=
    (Varies.line _ _).congr (.of_forall fun r => (jac_mv (hv.differentiableAt (by decide)) r).symm)
  have wm := w.map (hm.contDiffAt.differentiableAt (by decide))
  have hd := pc_diff (z := j1 m x) hm.det_ne
  have wp := w.map (hd.comp x (j1_diff hm.contDiffAt))
  have wr := wj.transp.mv (wp.add (wm.mv (streak_var hm hv)))
  simp only [mulVec_zero, zero_add, add_zero, transpose_one, one_mulVec] at wr
  apply ((pull_var hm.contDiffAt hv).map hd).unique (wr.congr ?_)
  have hj := continuous_id'.matrix_det.tendsto (1 : M)
  filter_upwards [w.tendsto.eventually (hm.eventually (by decide)),
    (hj.comp wj.tendsto).eventually (eventually_ne_nhds (by simp : (1 : M).det ≠ 0))] with r hr hd
  have hf : ContDiffAt ℝ 2 (mv v r) x := contDiffAt_id.add (hv.const_smul r)
  exact (principal_pull hf hd (hr.of_le (by decide))).symm

variable {p : X → Param} {σ : X → ℝ} {u k : X → G}

theorem phys_diff (hσ : DifferentiableAt ℝ σ x) (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (fun y => phys (σ y) (u y)) x := by
  have ht := (phys_cd (x := (σ x, u x)) (n := 1) contDiffAt_fst contDiffAt_snd).differentiableAt
    (by decide)
  exact ht.comp x (hσ.prodMk hu)

theorem grad_phys {p : Param} (hσ : DifferentiableAt ℝ σ x)
    (hu : DifferentiableAt ℝ u x) (hd : p.2.1.1 = grad σ x) :
    grad (fun y => mat (phys (σ y) (u y))) x =
      Real.exp (theta (σ x) (u x)) • m1 (p, j1 u x) := by
  funext i
  have he := congrFun (congrArg Prod.snd (j1_phys hu hσ hd)) i
  simp only [j1, grad, Prod.smul_snd, Pi.smul_apply] at he
  unfold grad
  rw [pd_clm_comp mat (phys_diff hσ hu), he, map_smul]
  rfl

/-- The first order comparison to the ordinary gauge. -/
theorem C_metric {p : Param} (hs : p.1.1 = s x) (hd : p.2.1.1 = grad σ x)
    (hσ : DifferentiableAt ℝ σ x) (hu : DifferentiableAt ℝ u x) :
    C (p, j1 u x) = PDE.Ein.C s (fun y => mat (phys (σ y) (u y))) x := by
  rw [PDE.Ein.C, grad_phys hσ hu hd, phys, map_smul, gauge_smul (Real.exp_pos _), ← hs]
  rfl

theorem vary_eq (σ : ℝ) (u k : G) :
    fderiv ℝ (fun z : ℝ × G => phys z.1 z.2) (σ, u) (0, k) = vary σ u k := by
  have hh := (phys_cd (x := (σ, u)) (n := 1) contDiffAt_fst contDiffAt_snd).differentiableAt
    (by decide)
  have hk : DifferentiableAt ℝ (phys σ) u :=
    (phys_cd (n := 1) contDiffAt_const contDiffAt_id).differentiableAt (by decide)
  have w := Varies.line u k
  rw [← fderiv_phys]
  exact (((Varies.const σ).prodMk w).map hh).unique (w.map hk)

theorem matjet_var (hσ : DifferentiableAt ℝ σ x) (hu : DifferentiableAt ℝ u x)
    (hk : DifferentiableAt ℝ k x) :
    Varies (fun r => j1 (fun y => mat (phys (σ y) ((u + r • k) y))) x)
      (j1 (fun y => mat (phys (σ y) (u y))) x)
      (j1 (fun y => mat (vary (σ y) (u y) (k y))) x) := by
  let p := fun y => (σ y, u y)
  let q := fun y => ((0 : ℝ), k y)
  let A := fun z : ℝ × G => phys z.1 z.2
  have hp : DifferentiableAt ℝ p x := hσ.prodMk hu
  have hq : DifferentiableAt ℝ q x := (differentiableAt_const _).prodMk hk
  have ha (z) : ContDiffAt ℝ 2 A z := phys_cd contDiffAt_fst contDiffAt_snd
  have w := Varies.post_line hp hq (mat.contDiff.contDiffAt.comp (p x) (ha _))
  have he y : fderiv ℝ (mat ∘ A) (p y) (q y) = mat (vary (σ y) (u y) (k y)) := by
    rw [fderiv_comp _ mat.differentiableAt ((ha _).differentiableAt (by decide)),
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, ← vary_eq]
  simp only [he] at w
  simpa only [Function.comp_def, A, p, q, Prod.smul_fst, Prod.smul_snd, smul_zero, Prod.fst_add,
    Prod.snd_add, add_zero, Pi.add_apply, Pi.smul_apply] using w

theorem gauge_var {p : Param} (hs : p.1.1 = s x) (hd : p.2.1.1 = grad σ x)
    (hσ : DifferentiableAt ℝ σ x) (hu : DifferentiableAt ℝ u x)
    (hk : DifferentiableAt ℝ k x) (h : Good (u x)) :
    fderiv ℝ C (p, j1 u x) (0, j1 k x) =
      fderiv ℝ pc (j1 (fun y => mat (phys (σ y) (u y))) x)
          (j1 (fun y => mat (vary (σ y) (u y) (k y))) x) +
        gBase (s x) (phys (σ x) (u x)) (vary (σ x) (u x) (k x)) := by
  have wz : Varies (fun r => j1 (u + r • k) x) (j1 u x) (j1 k x) :=
    (Varies.line _ _).congr (.of_forall fun r => (j1_line hu hk r).symm)
  have hdC : DifferentiableAt ℝ C (p, j1 u x) :=
    (C_cd (n := 1) (x := (p, j1 u x)) contDiffAt_id h).differentiableAt (by decide)
  have wm := matjet_var hσ hu hk
  have wg := wm.fst.clm ten
  simp only [j1, ten_mat] at wg
  have ha := (wm.map (pc_diff (h.phys_det _))).add
    (wg.map (Reaction.base_diff (h.phys_det _) (s x)))
  apply (((Varies.const p).prodMk wz).map hdC).unique (ha.congr (.of_forall fun r => ?_))
  exact (C_metric hs hd hσ (hu.add (hk.const_smul r))).symm

/-- Can rotate the scale by a constant to have the scale-chart body agree
with the physical metric at the test point. This doesn't affect first jets
of settings or log gradient. -/
theorem normalize {t Λ} {n : ℕ∞ω} (hp : p =ᶠ[𝓝 x] params s σ t Λ)
    (hσ : ContDiffAt ℝ n σ x) (u : X → G) :
    ∃ σ', ContDiffAt ℝ n σ' x ∧ theta (σ' x) (u x) = 0 ∧
      (∀ᶠ y in 𝓝 x, (p y).1 = j1 s y) ∧
      (∀ᶠ y in 𝓝 x, (p y).2.1.1 = grad σ' y) := by
  refine ⟨fun y => σ y - theta (σ x) (u x), hσ.sub contDiffAt_const, ?_, ?_, ?_⟩
  · unfold theta
    ring
  · filter_upwards [hp] with y hy
    rw [hy]; rfl
  · filter_upwards [hp] with y hy
    rw [hy]
    funext i
    exact (pd_sub_const _).symm

theorem act_diff (hσ : ContDiffAt ℝ 2 σ x) (hu : ContDiffAt ℝ 2 u x) (h : Good (u x))
    (hv : ContDiffAt ℝ 2 v x) (hp : ∀ᶠ y in 𝓝 x, (p y).2.1.1 = grad σ y) :
    DifferentiableAt ℝ (fun y => J (p y, j1 u y) (j1 v y)) x := by
  let r := fun y => ((0, (grad σ y, 0), 0) : Param)
  have hr : ContDiffAt ℝ 1 r x :=
    contDiffAt_const.prodMk
      (((j1_cd hσ (by decide)).snd.prodMk contDiffAt_const).prodMk contDiffAt_const)
  have hj : DifferentiableAt ℝ (fun y => J (r y, j1 u y) (j1 v y)) x :=
    ((J_cd (hr.prodMk (j1_cd hu (by decide))) h).clm_apply
      (j1_cd hv (by decide))).differentiableAt (by decide)
  refine hj.congr_of_eventuallyEq ?_
  filter_upwards [hp] with y hy
  rw [J_congr (z := (p y, j1 u y)) (z' := (r y, j1 u y)) (state_basic rfl hy) rfl]

theorem lie_truncated (g : X → G) (v : X → X) :
    lie (j1 g x) (j1 v x) =
      lie (g x, 0) (j1 v x) + fderiv ℝ g x (v x) := by
  rw [fderiv_apply_eq_sum_pd, add_comm]
  simp only [lie, j1, grad, Finset.sum_add_distrib, Pi.zero_apply, smul_zero, zero_add]

theorem den_boxX {u : G} (h : Good u) (d : Hess X) :
    den u • boxJet (psym u) d = boxJet (invG u) d := by
  simp only [boxJet, psym, Finset.smul_sum, smul_smul, Matrix.smul_apply, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ h.den_pos.ne', one_mul]

theorem base_d (m : M) (s : X → Settings) (w : X) :
    ∑ i, w i • gaugeBase (grad s x i) m = gaugeBase (fderiv ℝ s x w) m := by
  let L := IsLinearMap.mk' _ (Reaction.base_linear m)
  change ∑ i, w i • L (pd i s x) = L (fderiv ℝ s x w)
  rw [fderiv_apply_eq_sum_pd, map_sum]
  simp only [map_smul]

theorem x_rhs (hp : (p x).1 = j1 s x) (h : Good (u x)) (v : X → X) :
    normX (u x) *ᵥ (xw (p x, j1 u x)).resid (j2 v x) =
      mat (body (u x)) *ᵥ boxJet (invG (u x)) (hess v x) +
      ((jacmat v x)ᵀ *ᵥ H (p x, j1 u x) +
        gBase (s x) (body (u x)) (lie (body (u x), 0) (j1 v x)) -
        gaugeBase (fderiv ℝ s x (v x)) (mat (body (u x)))) := by
  rw [normX, LC.resid, mulVec_neg, smul_mulVec, neg_smul, neg_neg,
    ← mulVec_smul, smul_add, xw_a, xw_lower]
  unfold xLower
  simp only [j2, j1, hp, den_boxX h]
  rw [base_d, psym, smul_mulVec, smul_inv_smul₀ h.den_pos.ne', mulVec_add]
  simp only [invG, mv_inv h.det_ne]
  rfl

theorem deriv_constraint (hg : ContDiffAt ℝ 2 g x) (hs : ContDiffAt ℝ 1 s x)
    (h : (mat (g x)).det ≠ 0) (w)
    (he : constraint p u =ᶠ[𝓝 x] PDE.Ein.C s (fun y => mat (g y))) :
    fderiv ℝ (constraint p u) x w =
      fderiv ℝ (pc ∘ j1 (fun y => mat (g y))) x w +
        (gBase (s x) (g x) (fderiv ℝ g x w) +
          gaugeBase (fderiv ℝ s x w) (mat (g x))) := by
  let m := fun y => mat (g y)
  have hm := mat_isMetricAt hg h
  have v := Varies.line x w
  have vc := v.map ((C_regular hs hm.contDiffAt h).differentiableAt (by decide))
  have vb := Reaction.varies_base (v.map (hs.differentiableAt (by decide)))
    (v.map (hg.differentiableAt (by decide))) h
  have hd := pc_diff (z := j1 m x) h
  rw [he.fderiv_eq]
  exact vc.unique ((v.map (hd.comp x (j1_diff hm.contDiffAt))).add vb)

theorem variation [CurvatureAPI] {t Λ} (hp : p =ᶠ[𝓝 x] params s σ t Λ)
    (hs : ContDiffAt ℝ 1 s x) (hσ : ContDiffAt ℝ 2 σ x)
    (hu : ContDiffAt ℝ 2 u x) (h : Good (u x))
    (hv : ContDiffAt ℝ 2 v x) :
    fderiv ℝ C (p x, j1 u x) (0, j1 (fun y => J (p y, j1 u y) (j1 v y)) x) =
      normX (u x) *ᵥ (xw (p x, j1 u x)).resid (j2 v x) +
        fderiv ℝ (constraint p u) x (v x) := by
  obtain ⟨σ, hσ, h0, hps, hpd⟩ := normalize hp hσ u
  let g := fun y => phys (σ y) (u y)
  let m := fun y => mat (g y)
  let k := fun y => J (p y, j1 u y) (j1 v y)
  have hk := act_diff hσ hu h hv hpd
  have hg : ContDiffAt ℝ 2 g x := phys_cd hσ hu
  have hg0 : g x = body (u x) := by simp [g, phys, h0]
  have hd : (mat (g x)).det ≠ 0 := hg0.symm ▸ h.det_ne
  have hu1 := hu.differentiableAt (by decide)
  have hs1 := hσ.differentiableAt (by decide)
  have hc : constraint p u =ᶠ[𝓝 x] PDE.Ein.C s m := by
    filter_upwards [hps, hpd, hσ.eventually (by decide), hu.eventually (by decide)]
      with y hp1 hp2 hy hz
    exact C_metric (congrArg Prod.fst hp1) hp2 (hy.differentiableAt (by decide))
      (hz.differentiableAt (by decide))
  have hvar : (fun y => vary (σ y) (u y) (k y)) =ᶠ[𝓝 x]
      fun y => lie (j1 g y) (j1 v y) := by
    filter_upwards [hpd, hσ.eventually (by decide), hu.eventually (by decide),
      hu.continuousAt.tendsto.eventually (isOpen_good.eventually_mem h)] with y hp2 hy hz hgood
    exact J_phys (hz.differentiableAt (by decide)) (hy.differentiableAt (by decide)) hp2 hgood _
  have hvar' : (fun y => mat (vary (σ y) (u y) (k y))) =ᶠ[𝓝 x] Coord.lieDeriv v m := by
    filter_upwards [hvar, hg.eventually (by decide)] with y hy hz
    rw [hy]; exact lie_j1 (hz.differentiableAt (by decide)) v
  have hpc : pc (j1 m x) = H (p x, j1 u x) := by
    have hgrad : grad m x = m1 (p x, j1 u x) := by
      simpa only [h0, Real.exp_zero, one_smul] using grad_phys hs1 hu1 hpd.self_of_nhds
    have hm0 : m x = m0 (p x, j1 u x) := congrArg mat hg0
    rw [j1, hm0, hgrad]; rfl
  have hv' := gauge_var (s := s) (congrArg Prod.fst hps.self_of_nhds) hpd.self_of_nhds hs1 hu1 hk h
  change _ = fderiv ℝ pc (j1 m x) (j1 (fun y => mat (vary (σ y) (u y) (k y))) x) +
    gBase (s x) (g x) (vary (σ x) (u x) (k x)) at hv'
  have hm : Coord.IsMetricAt 2 m x := mat_isMetricAt hg hd
  rw [hv', hvar.eq_of_nhds, j1_congr hvar', pc_lie hm hv, hpc, lie_truncated,
    deriv_constraint hg hs hd _ hc, x_rhs hps.self_of_nhds h, map_add]
  simp only [m, hg0, invG]
  abel

end Chart
end Reduced

/-!
# Constraint propagation and linearization in the local reduced system

Here we match the scale-chart equations (`Reduced`) and physical-metric Einstein
and gauge expressions; give the propagation calculation, including the variation
of these identities (actual fields, not requiring jets to solve a PDE); and finish
the proofs for `ReducedAPI`. The ingredients for the calculation are:

* the physical harmonic-type reduction (`PDE.Ein`),
* Euler density and Ricci identities (`Geometry`),
* commuting spatial derivatives with variation of fields (`Varies`).

We need these exact conclusions, not just propagation on solutions,
to handle the constraints in settings as varied as linear control,
WKB interactions, the two-scale estimates, or varying the scale split.
-/

namespace Reduced

namespace Ward

open SmoothBranching.PDE.Ein

variable {p q : X → Param} {s s' : X → Settings} {σ : X → ℝ}
  {u v : X → G} {t t' : X → LoadPair} {Λ : ℝ} {x : X}

/-! ## Second derivatives in the scale chart -/

def radius (σ : X → ℝ) (u : X → G) (x : X) := Real.exp (theta (σ x) (u x))

theorem pd_radius (hσ : DifferentiableAt ℝ σ x) (hu : DifferentiableAt ℝ u x)
    {p : Param} (hp : p.2.1.1 = grad σ x) (i) :
    pd i (radius σ u) x = radius σ u x * rho (p, j1 u x) i := by
  rw [rho, hp]
  exact DFunLike.congr_fun
    (hσ.hasFDerivAt.add ((sizeL.hasFDerivAt.comp x hu.hasFDerivAt).const_mul 2)).exp.fderiv
    (Pi.single i 1)

theorem rho_params (s σ t Λ u x i) :
    rho (params s σ t Λ x, j1 u x) i = pd i σ x + 2 * sizeL (pd i u x) := rfl

theorem pd_rho (hσ : ContDiffAt ℝ 2 σ x) (hu : ContDiffAt ℝ 2 u x) (s t Λ i j) :
    pd i (fun y => rho (params s σ t Λ y, j1 u y) j) x =
      (params s σ t Λ x).2.1.2 i j + 2 * size (hess u x i j) := by
  have hd := (hσ.pd j (m := 1) le_rfl).differentiableAt one_ne_zero
  have he := (hu.pd j (m := 1) le_rfl).differentiableAt one_ne_zero
  simp only [rho_params]
  have hf : DifferentiableAt ℝ (fun y => 2 * sizeL (pd j u y)) x :=
    (sizeL.differentiableAt.comp x he).const_mul _
  rw [pd_fun_add hd hf, pd_const_mul,
    pd_clm_comp sizeL he, ← grad2_apply hσ]; rfl

theorem hess_phys (hσ : ContDiffAt ℝ 2 σ x) (hu : ContDiffAt ℝ 2 u x) (s t Λ i j) :
    hess (fun y => phys (σ y) (u y)) x i j =
      radius σ u x • m2 (params s σ t Λ x, j1 u x) (hess u x) i j := by
  let z y := (params s σ t Λ y, j1 u y)
  have e : pd j (fun y => phys (σ y) (u y)) =ᶠ[𝓝 x]
      (fun y => radius σ u y • (dBody (u y) (pd j u y) + rho (z y) j • body (u y))) := by
    filter_upwards [hσ.eventually (by decide), hu.eventually (by decide)] with y hy hv
    exact congrArg (fun j₁ => j₁.2 j)
      (j1_phys (hv.differentiableAt (by decide)) (hy.differentiableAt (by decide))
        (p := (z y).1) rfl)
  have hdσ := hσ.differentiableAt (by decide)
  have hdu := hu.differentiableAt (by decide)
  have hi := (hσ.pd j (m := 1) le_rfl).differentiableAt one_ne_zero
  have hj := (hu.pd j (m := 1) le_rfl).differentiableAt one_ne_zero
  have hr : DifferentiableAt ℝ (radius σ u) x :=
    (theta_cd hσ hu).exp.differentiableAt (by decide)
  have hdb := (dBody_cd hu).differentiableAt (by decide)
  have ha : DifferentiableAt ℝ (fun y => dBody (u y) (pd j u y)) x := hdb.clm_apply hj
  have hb := (body_cd hu).differentiableAt (by decide)
  have hc : DifferentiableAt ℝ (fun y => rho (z y) j) x :=
    hi.add ((sizeL.differentiableAt.comp x hj).const_mul 2)
  have hbc : DifferentiableAt ℝ (fun y => rho (z y) j • body (u y)) x := hc.smul hb
  have hadd : DifferentiableAt ℝ (fun y => dBody (u y) (pd j u y) + rho (z y) j • body (u y)) x :=
    ha.add hbc
  refine e.pd_eq.trans ?_
  rw [pd_fun_smul hr hadd, pd_radius hdσ hdu (p := (z x).1) rfl, pd_fun_add ha hbc,
    pd_clm_apply hdb hj, pd_fun_comp (dBody_deriv _).differentiableAt hdu,
    (dBody_deriv _).fderiv, pd_fun_smul hc hb, pd_fun_comp (body_deriv _).differentiableAt hdu,
    (body_deriv _).fderiv, m2, lift_mulVec, corr]
  dsimp only [z]
  rw [pd_rho hσ hu]
  rw [mul_smul, ← smul_add, add_smul]
  dsimp only [state, j1, grad, hess]
  congr 1
  abel

theorem wave_phys (hσ : ContDiffAt ℝ 2 σ x) (hu : ContDiffAt ℝ 2 u x) (s t Λ) :
    wavePrincipal (mat (phys (σ x) (u x)))⁻¹ (fun y => phys (σ y) (u y)) x =
      boxJet (invG (u x)) (m2 (params s σ t Λ x, j1 u x) (hess u x)) := by
  rw [invG_phys (σ x)]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  change _ • hess _ x i j = _
  rw [hess_phys hσ hu s t Λ, Matrix.smul_apply, smul_eq_mul, mul_comm, mul_smul]
  rfl

theorem ten_wave (hσ : ContDiffAt ℝ 2 σ x) (hu : ContDiffAt ℝ 2 u x) (s t Λ) :
    ten (FΛ Λ s (fun y => mat (phys (σ y) (u y))) x) =
      physF (params s σ t Λ x, j1 u x) (hess u x) := by
  let z := (params s σ t Λ x, j1 u x)
  have e : mat (phys (σ x) (u x)) = radius σ u x • m0 z := map_smul mat _ _
  have hp : (2 * Λ) • phys (σ x) (u x) = (2 * pot z) • body (u x) := by
    simp only [phys, smul_smul, theta, Real.exp_add, pot, z, params, j1, mul_assoc]
  have hg : grad (fun y => mat (phys (σ y) (u y))) x = radius σ u x • m1 z :=
    Chart.grad_phys (hσ.differentiableAt (by decide)) (hu.differentiableAt (by decide)) rfl
  have hr : 0 < radius σ u x := Real.exp_pos _
  rw [FΛ, F, wavePrincipal_clm _ mat (phys_cd hσ hu), wave_phys hσ hu s t Λ,
    symmMat_of_isSymm (isSymm_mat _), map_add, map_sub, ten_mat, map_smul, ten_mat, hp,
    e, hg, P_smul hr]
  rfl

theorem resid_phys {p s σ t Λ} {u : X → G} {x} (hp : p = params s σ t Λ x)
    (hσ : ContDiffAt ℝ 2 σ x) (hu : ContDiffAt ℝ 2 u x) (h : Good (u x)) :
  normE (u x) *ᵥ form.resid (p, j2 u x) =
    -(dewitt (body (u x)) *ᵥ ten (FΛ Λ s (fun y => mat (phys (σ y) (u y))) x)) -
      loadT (u x) (t x) := by
  subst p
  rw [ten_wave hσ hu s t Λ]
  exact norm_resid (z := (params s σ t Λ x, j1 u x)) h _

theorem dewitt_phys (σ : ℝ) (u : G) :
    dewitt (phys σ u) = dewitt (body u) :=
  dewitt_smul (Real.exp_ne_zero _) _

public theorem B_phys {p : Param} {s} (hs : p.1.1 = s) (σ : ℝ) (u : G) (c) :
    B (p, u) c = Bfun s (phys σ u) c := by
  subst s
  rw [Bfun, dewitt_phys, phys, map_smul, feed_smul (Real.exp_pos _)]
  rfl

theorem constraint_phys (hp : p =ᶠ[𝓝 x] params s σ t Λ)
    (hσ : ContDiffAt ℝ 2 σ x) (hu : ContDiffAt ℝ 2 u x) :
    constraint p u =ᶠ[𝓝 x] PDE.Ein.C s (fun y => mat (phys (σ y) (u y))) := by
  filter_upwards [hp, hσ.eventually (by decide), hu.eventually (by decide)] with y hy hd he
  rw [constraint, hy]
  exact Chart.C_metric rfl rfl (hd.differentiableAt (by decide)) (he.differentiableAt (by decide))

section Ward

variable [GeometryAPI] [Reduction]

theorem ein_correction {g : X → G} (hg : ContDiffAt ℝ 2 g x) (h : (mat (g x)).det ≠ 0)
    (hs : ContDiffAt ℝ 1 s x) (Λ) :
    ein Λ (j2 g x) +
      Bfun (s x) (g x) (j1 (PDE.Ein.C s (fun y => mat (g y))) x) =
      -(dewitt (g x) *ᵥ ten (FΛ Λ s (fun y => mat (g y)) x)) := by
  have he := congrArg ten (ricci_sub_eq Λ hs (mat_isMetricAt hg h))
  rw [map_sub, map_smul, ten_mat, ricExpr, map_sub, map_smul] at he
  rw [ein_ricci hg h, he, mulVec_sub, mulVec_smul, Bfun]
  dsimp only [j1]
  module

theorem ward {p s σ t Λ} {u : X → G} {x} (hp : p =ᶠ[𝓝 x] params s σ t Λ)
    (hs : ContDiffAt ℝ 1 s x) (hσ : ContDiffAt ℝ 2 σ x)
    (hu : ContDiffAt ℝ 2 u x) (h : Good (u x)) :
  normE (u x) *ᵥ form.resid (p x, j2 u x) =
    ein Λ (j2 (fun y => phys (σ y) (u y)) x) +
      B (p x, u x) (j1 (constraint p u) x) - loadT (u x) (t x) := by
  have e : (p x).1.1 = s x := by rw [hp.self_of_nhds]; rfl
  rw [resid_phys hp.self_of_nhds hσ hu h, j1_congr (constraint_phys hp hσ hu),
    B_phys e (σ x), ein_correction (phys_cd hσ hu) (h.phys_det _) hs, dewitt_phys]

end Ward

/-! ## Varying the Ward identity

No regularity is imposed on the stress. To exploit that several expressions
use just the leading parameter slots we work with a truncation.
-/

def light (p : Param) : Param :=
  ((p.1.1, 0), (p.2.1.1, 0), 0)

theorem light_line (p q) (r : ℝ) :
    light (p + r • q) = light p + r • light q := by
  simp only [light, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]; rfl

theorem light_cd {n : ℕ∞ω} (hp : p =ᶠ[𝓝 x] params s σ t Λ)
    (hs : ContDiffAt ℝ n s x) (hσ : ContDiffAt ℝ (n + 1) σ x) :
    ContDiffAt ℝ n (light ∘ p) x := by
  have h : ContDiffAt ℝ n (light ∘ params s σ t Λ) x :=
    (hs.prodMk contDiffAt_const).prodMk
      (((hσ.grad le_rfl).prodMk contDiffAt_const).prodMk contDiffAt_const)
  exact h.congr_of_eventuallyEq (hp.fun_comp light)

theorem lightC (p j) : C (light p, j) = C (p, j) := rfl

theorem diff_C {j : Jet1 G} (h : Good j.1) (p) : DifferentiableAt ℝ C (p, j) :=
  (C_cd (x := (p, j)) (n := 1) contDiffAt_id h).differentiableAt one_ne_zero

theorem deriv_light {j : Jet1 G} (h : Good j.1) (p q k) :
    fderiv ℝ C (p, j) (q, k) =
      fderiv ℝ C (light p, j) (light q, k) := by
  refine ((Varies.line _ _).map (diff_C h p)).unique
    (((Varies.line _ _).map (diff_C h (light p))).congr ?_)
  exact .of_forall fun r => by
    change C (light p + r • light q, j + r • k) = _
    rw [← light_line, lightC]; rfl

theorem dConstraint_light (hu : ContinuousAt u x) (h : Good (u x)) (p q v) :
    dConstraint p u q v =ᶠ[𝓝 x]
      (fun y => fderiv ℝ C (light (p y), j1 u y) (light (q y), j1 v y)) := by
  filter_upwards [hu.tendsto.eventually (isOpen_good.eventually_mem h)] with y hy
  exact deriv_light (j := j1 u y) hy ..

theorem vary_constraint (hp : DifferentiableAt ℝ (light ∘ p) x)
    (hq : DifferentiableAt ℝ (light ∘ q) x) (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) (h : Good (u x)) :
    Varies (fun r => j1 (constraint (p + r • q) (u + r • v)) x)
      (j1 (constraint p u) x)
      (j1 (dConstraint p u q v) x) := by
  rw [j1_congr (dConstraint_light hu.continuousAt h p q v)]
  have hc : ContDiffAt ℝ 2 C (light (p x), j1 u x) := C_cd contDiffAt_id h
  refine (Varies.post_line (hp.prodMk (j1_diff hu)) (hq.prodMk (j1_diff hv)) hc).congr
    (.of_forall fun r => j1_congr ?_)
  filter_upwards [hu.eventually (by decide), hv.eventually (by decide)] with y hy hz
  change C (light (p y) + r • light (q y), j1 u y + r • j1 v y) = _
  rw [constraint, ← light_line, lightC,
    j1_line (hy.differentiableAt (by decide)) (hz.differentiableAt (by decide))]
  rfl

theorem vary_phys (hσ : ContDiffAt ℝ 2 σ x)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    Varies (fun r => j2 (fun y => phys (σ y) ((u + r • v) y)) x)
      (j2 (fun y => phys (σ y) (u y)) x)
      (j2 (fun y => vary (σ y) (u y) (v y)) x) := by
  have ha : ContDiffAt ℝ 3 (fun z : ℝ × G => phys z.1 z.2) (σ x, u x) :=
    phys_cd contDiffAt_fst contDiffAt_snd
  have he := Varies.j2_post (hσ.prodMk hu) ((contDiffAt_const (c := 0)).prodMk hv) ha
  simp only [Chart.vary_eq] at he
  refine he.congr (.of_forall fun r => j2_congr (.of_forall fun y => ?_))
  change phys (σ y + r • 0) _ = _
  rw [smul_zero, add_zero]; rfl

theorem params_line (hp : p =ᶠ[𝓝 x] params s σ t Λ)
    (hs : ContDiffAt ℝ 1 s x) (hq : q =ᶠ[𝓝 x] params s' 0 t' 0)
    (hs' : ContDiffAt ℝ 1 s' x) (r : ℝ) :
    (p + r • q) =ᶠ[𝓝 x] params (s + r • s') σ (t + r • t') Λ := by
  filter_upwards [hp, hq, hs.eventually (by decide), hs'.eventually (by decide)]
    with y hp hq hs hs'
  have e : j1 (grad (0 : X → ℝ)) y = 0 :=
    congrArg (fun p => (p y).2.1) params_zero
  simp only [Pi.add_apply, Pi.smul_apply, hp, hq, params,
    j1_line (hs.differentiableAt one_ne_zero) (hs'.differentiableAt one_ne_zero), e, zero_mul,
    Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]

theorem dWard [GeometryAPI] [Reduction] {p s σ t Λ q s' t'} {u v : X → G} {x}
    (hp : p =ᶠ[𝓝 x] params s σ t Λ)
    (hs : ContDiffAt ℝ 1 s x) (hσ : ContDiffAt ℝ 2 σ x)
    (hu : ContDiffAt ℝ 2 u x) (h : Good (u x))
    (hq : q =ᶠ[𝓝 x] params s' 0 t' 0)
    (hs' : ContDiffAt ℝ 1 s' x) (hv : ContDiffAt ℝ 2 v x) :
  fderiv ℝ normE (u x) (v x) *ᵥ form.resid (p x, j2 u x) +
      normE (u x) *ᵥ fderiv ℝ form.resid (p x, j2 u x) (q x, j2 v x) =
    fderiv ℝ (ein Λ) (j2 (fun y => phys (σ y) (u y)) x)
      (j2 (fun y => vary (σ y) (u y) (v y)) x) +
    (fderiv ℝ B (p x, u x) (q x, v x) (j1 (constraint p u) x) +
      B (p x, u x) (j1 (dConstraint p u q v) x)) -
      (fderiv ℝ loadT (u x) (v x) (t x) + loadT (u x) (t' x)) := by
  have nh : ContDiffAt ℝ 1 normE (u x) := normE_cd contDiffAt_id h
  have bh : ContDiffAt ℝ 1 B (p x, u x) := B_cd contDiffAt_id h
  have eh : ContDiffAt ℝ 1 (ein Λ) (j2 (fun y => phys (σ y) (u y)) x) :=
    ein_cd contDiffAt_const contDiffAt_id (h.phys_det _)
  have ul := Varies.line (u x) (v x)
  have pl := Varies.line (p x) (q x)
  have jl : Varies (fun r => j2 (u + r • v) x) (j2 u x) (j2 v x) :=
    (Varies.line _ _).congr (.of_forall fun r => (j2_line hu hv r).symm)
  have left := (ul.map (nh.differentiableAt one_ne_zero)).mv
    ((pl.prodMk jl).map (resid_diff h))
  have e := (vary_phys hσ hu hv).map (eh.differentiableAt one_ne_zero)
  have bl := (pl.prodMk ul).map (bh.differentiableAt one_ne_zero)
  have cl := vary_constraint
    ((light_cd hp hs hσ).differentiableAt one_ne_zero)
    ((light_cd hq hs' contDiffAt_const).differentiableAt one_ne_zero) hu hv h
  have l : ContDiffAt ℝ 1 loadT (u x) := loadT_cd contDiffAt_id h
  have ll := (ul.map l.differentiableAt_one).clm_apply (Varies.line (t x) (t' x))
  have right := (e.add (bl.clm_apply cl)).sub ll
  refine left.unique (right.congr ?_)
  filter_upwards [ul.tendsto.eventually (isOpen_good.eventually_mem h)] with r hr
  exact (ward (params_line hp hs hq hs' r)
    (hs.add (hs'.const_smul r)) hσ (hu.add (hv.const_smul r)) hr).symm

/-! ## Divergence of the constraint correction

`DB` is the operator subject to damping, with the wave part in `cw`.
This calculation is closely related to constraint propagation
in `PDE.Ein.ReduceSmooth`, but needed on arbitrary constraint input,
not necessarily the gauge of a metric. We combine the same elementary gradient
rules with our density divergence formula (`dvg_dewitt`).
-/

section Correction

/-- Chain rule for the feedback term; also done internally in
`PDE.Ein.ReduceSmooth`. Here we use the variations calculus. -/
theorem vary_feed {S : ℝ → Settings} {M' : ℝ → M} {c : ℝ → X}
    {s ds m dm v dv} (i)
    (hs : Varies S s (ds i)) (hm : Varies M' m (dm i))
    (hc : Varies c v (dv i)) (hd : m.det ≠ 0) :
    Varies (fun r => feed (S r) (M' r) (c r)) (feed s m v) (dFeed s ds m dm v dv i) := by
  simp only [dFeed, feed, ← Finset.sum_add_distrib]
  apply Varies.sum
  intro j
  have h : ContDiffAt ℝ 1 (fun z : Settings × M => feedCol z.1 z.2 j) (s, m) :=
    feedCol_cd (x := (s, m)) contDiffAt_fst contDiffAt_snd hd j
  exact (hc.apply j).smul ((hs.prodMk hm).map (h.differentiableAt one_ne_zero))

def cut (s : X → Settings) (m : X → M) (c : X → X) (x : X) : M :=
  feed (s x) (m x) (c x) - symGrad (grad c x)

theorem cut_sym (s m c x) : (cut s m c x).IsSymm :=
  (feed_symm ..).sub (isSymm_symmMat _)

section
variable {m : X → M} {c : X → X} (hs : ContDiffAt ℝ 1 s x) (hm : ContDiffAt ℝ 1 m x)
  (hd : (m x).det ≠ 0) (hc : ContDiffAt ℝ 2 c x)
include hs hm hd hc

theorem cut_diff : DifferentiableAt ℝ (cut s m c) x :=
  ((feed_cd hs hm (hc.of_le one_le_two) hd).sub
    (symGrad_cd (hc.grad le_rfl))).differentiableAt one_ne_zero

theorem grad_cut :
    grad (cut s m c) x =
      dFeed (s x) (grad s x) (m x) (grad m x) (c x) (grad c x) -
      fun i => symGrad (grad (grad c) x i) := by
  let L := (IsLinearMap.mk' _ symGrad_linear).toContinuousLinearMap
  funext i
  have l := Varies.line x (Pi.single i 1)
  refine (l.map (cut_diff hs hm hd hc)).unique (x' := cut s m c x) ?_
  have e := vary_feed (ds := grad s x) (dm := grad m x) (dv := grad c x) i
    (l.map (hs.differentiableAt one_ne_zero)) (l.map (hm.differentiableAt one_ne_zero))
    (l.map (hc.differentiableAt (by decide))) hd
  exact e.sub ((l.map ((hc.grad (k := 1) le_rfl).differentiableAt one_ne_zero)).clm L)

theorem cut_Q (hsym : (m x).IsSymm) :
    gaugePrincipal (m x) (grad (cut s m c) x) -
      cut s m c x *ᵥ contractGamma (m x) (gamma (m x) (grad m x)) =
    (1/2 : ℝ) •
      (Q (s x) (grad s x) (m x) (grad m x) (j1 c x, 0) - boxJet (m x)⁻¹ (hess c x)) := by
  rw [grad_cut hs hm hd hc, (gaugePrincipal_linear _).map_sub,
    box_symbol hsym _ (grad2_swap hc), hess_grad hc, Q_apply]
  simp only [cut, Qfun, ricExpr, j1, Prod.fst_zero, Prod.snd_zero, smul_zero, sub_zero,
    add_zero, sub_mulVec, boxJet]
  module

end

theorem dvgB {g : X → G} {c : X → X} (hs : ContDiffAt ℝ 1 s x) (hg : ContDiffAt ℝ 1 g x)
    (hd : (mat (g x)).det ≠ 0) (hc : ContDiffAt ℝ 2 c x) :
    dvg (j1 g x) (j1 (fun y => Bfun (s y) (g y) (j1 c y)) x) =
      dvol (g x) • ((mat (g x))⁻¹ *ᵥ (1/2 : ℝ) •
        (Q (s x) (grad s x) (mat (g x)) (grad (fun y => mat (g y)) x) (j1 c x, 0) -
          boxJet (mat (g x))⁻¹ (hess c x))) := by
  let m y := mat (g y)
  let k y := ten (cut s m c y)
  have mk y : mat (k y) = cut s m c y := mat_ten_of_isSymm (cut_sym ..)
  have hm : ContDiffAt ℝ 1 m x := mat.contDiff.contDiffAt.comp x hg
  have hk : DifferentiableAt ℝ k x :=
    ten.differentiableAt.comp x (cut_diff hs hm hd hc)
  have e (y) : Bfun (s y) (g y) (j1 c y) = (2 : ℝ) • (dewitt (g y) *ᵥ k y) := by
    simp only [Bfun, j1, k, cut, m, map_sub, mulVec_sub]; module
  have ch := (gamma_eq m x).symm
  dsimp only [m] at ch
  rw [funext e, dvg_dewitt (hg.differentiableAt one_ne_zero) hk hd,
    funext mk, mk, ch]
  rw [← cut_Q hs hm hd hc (isSymm_mat _)]

theorem cw_resid {z : Param × Jet1 G} (h : Good z.2.1) (j) :
    normC z.2.1 *ᵥ (cw z).resid j =
      dvol (body z.2.1) • (invG z.2.1 *ᵥ (1/2 : ℝ) •
        (Q z.1.1.1 z.1.1.2 (m0 z) (m1 z) (j.1, 0) - boxJet (invG z.2.1) j.2)) := by
  have e : den z.2.1 • (cw z).resid j =
      Q z.1.1.1 z.1.1.2 (m0 z) (m1 z) (j.1, 0) - boxJet (invG z.2.1) j.2 := by
    rw [LC.resid, cw_a, cw_lower, cLower, smul_neg, smul_add, Chart.den_boxX h,
      neg_smul, smul_neg, smul_inv_smul₀ h.den_pos.ne']
    abel
  rw [← e, normC, smul_mulVec, mulVec_smul, mulVec_smul, smul_smul, smul_smul]
  congr 1
  ring

theorem DB {p s σ t Λ} {u : X → G} {x} (hp : p =ᶠ[𝓝 x] params s σ t Λ)
    (hs : ContDiffAt ℝ 1 s x) (hσ : ContDiffAt ℝ 1 σ x)
    (hu : ContDiffAt ℝ 1 u x) (h : Good (u x))
    {c} (hc : ContDiffAt ℝ 2 c x) :
  D (p x, j1 u x) (j1 (fun y => B (p y, u y) (j1 c y)) x) =
    normC (u x) *ᵥ (cw (p x, j1 u x)).resid (j2 c x) := by
  obtain ⟨τ, hτ, hr, hs', hd⟩ := Chart.normalize hp hσ u
  have hv := hu.differentiableAt one_ne_zero
  have hw := hτ.differentiableAt one_ne_zero
  have hd' := hd.self_of_nhds
  have he : phys (τ x) (u x) = body (u x) := by rw [phys, hr, Real.exp_zero, one_smul]
  have eb : (fun y => B (p y, u y) (j1 c y)) =ᶠ[𝓝 x]
      (fun y => Bfun (s y) (phys (τ y) (u y)) (j1 c y)) :=
    hs'.mono fun y hy => B_phys (congrArg Prod.fst hy) (τ y) (u y) _
  have hwave := cw_resid (z := (p x, j1 u x)) h (j2 c x)
  dsimp only [j1, j2] at hwave
  rw [hs'.self_of_nhds] at hwave
  rw [D_phys hv hw hd', j1_congr eb, dvgB hs (phys_cd hτ hu) (h.phys_det _) hc,
    Chart.grad_phys hw hv hd', hr, Real.exp_zero, one_smul, he]
  exact hwave.symm

end Correction

/-! ## Propagation

Apply Bianchi and its vacuum linearization to the Ward identities.
-/

section

variable (hp : p =ᶠ[𝓝 x] params s σ t Λ) (hs : ContDiffAt ℝ 2 s x)
  (hσ : ContDiffAt ℝ 3 σ x) (hu : ContDiffAt ℝ 3 u x) (h : Good (u x))
include hp hs hσ hu h

theorem c_cd : ContDiffAt ℝ 2 (constraint p u) x :=
  C_cd (z := fun y => (light (p y), j1 u y))
    ((light_cd hp hs hσ).prodMk (j1_cd hu le_rfl)) h

theorem dc_cd (hq : q =ᶠ[𝓝 x] params s' 0 t' 0)
    (hs' : ContDiffAt ℝ 2 s' x) (hv : ContDiffAt ℝ 3 v x) :
    ContDiffAt ℝ 2 (dConstraint p u q v) x := by
  have hi : ContDiffAt ℝ 3 C (light (p x), j1 u x) := C_cd contDiffAt_id h
  refine ContDiffAt.congr_of_eventuallyEq ?_ (dConstraint_light hu.continuousAt h p q v)
  exact ((hi.fderiv_right le_rfl).fun_comp x
    ((light_cd hp hs hσ).prodMk (j1_cd hu le_rfl))).clm_apply
      ((light_cd hq hs' contDiffAt_const).prodMk (j1_cd hv le_rfl))

theorem b_diff : DifferentiableAt ℝ (fun y => B (p y, u y)) x :=
  (B_cd ((light_cd hp hs hσ).prodMk (hu.of_le (by decide))) h).differentiableAt (by decide)

theorem propagate_aux {c : X → X} {w e : X → G}
    (hc : ContDiffAt ℝ 2 c x) (he : DifferentiableAt ℝ e x)
    (hz : dvg (j1 (fun y => phys (σ y) (u y)) x) (j1 e x) = 0)
    (hw : w =ᶠ[𝓝 x] fun y => e y + B (p y, u y) (j1 c y)) :
    normC (u x) *ᵥ (cw (p x, j1 u x)).resid (j2 c x) =
      D (p x, j1 u x) (j1 w x) := by
  have hbe := (b_diff hp hs hσ hu h).clm_apply (j1_diff hc)
  have hd : (p x).2.1.1 = grad σ x := by rw [hp.self_of_nhds]; rfl
  have h0 : D (p x, j1 u x) (j1 e x) = 0 := by
    rw [D_phys (hu.differentiableAt (by decide)) (hσ.differentiableAt (by decide)) hd, hz]
  have heq := (j1_congr hw).trans (j1_add he hbe)
  rw [heq, map_add, h0, zero_add, DB hp (hs.of_le one_le_two) (hσ.of_le (by decide))
    (hu.of_le (by decide)) h hc]

end

variable [GeometryAPI] [Reduction]

theorem propagate {p s σ t Λ} {u : X → G} {x} (hp : p =ᶠ[𝓝 x] params s σ t Λ)
    (hs : ContDiffAt ℝ 2 s x) (hσ : ContDiffAt ℝ 3 σ x)
    (hu : ContDiffAt ℝ 3 u x) (h : Good (u x)) :
  normC (u x) *ᵥ (cw (p x, j1 u x)).resid (j2 (constraint p u) x) =
    D (p x, j1 u x) (j1 (fun y => normE (u y) *ᵥ form.resid (p y, j2 u y) +
      loadT (u y) (t y)) x) := by
  have hg := phys_cd hσ hu
  refine propagate_aux hp hs hσ hu h (c_cd hp hs hσ hu h) ?_
    (dvg_ein hg (h.phys_det _) Λ) ?_
  · exact (ein_cd (n := 1) contDiffAt_const (j2_cd hg le_rfl) (h.phys_det _)).differentiableAt
      one_ne_zero
  · filter_upwards [hp.eventuallyEq_nhds, hs.eventually (by decide),
      hσ.eventually (by decide), hu.eventually (by decide),
      hu.continuousAt.tendsto.eventually (isOpen_good.eventually_mem h)]
      with y hy hs hσ hu h
    exact eq_sub_iff_add_eq.mp (ward hy (hs.of_le one_le_two) (hσ.of_le (by decide))
      (hu.of_le (by decide)) h)

omit [GeometryAPI] [Reduction] in
theorem j1_vanish {f : X → X} (h : ∀ᶠ y in 𝓝 x, f y = 0) :
    j1 f x = 0 :=
  (j1_congr (show f =ᶠ[𝓝 x] 0 from h)).trans (Prod.ext rfl (funext fun _ => pd_zero))

theorem dPropagate {p s σ Λ q s' t'} {u v : X → G} {x} (hp : p =ᶠ[𝓝 x] params s σ 0 Λ)
    (hs : ContDiffAt ℝ 2 s x) (hσ : ContDiffAt ℝ 3 σ x)
    (hu : ContDiffAt ℝ 3 u x) (h : Good (u x))
    (hc : ∀ᶠ y in 𝓝 x, constraint p u y = 0)
    (hf : ∀ᶠ y in 𝓝 x, form.resid (p y, j2 u y) = 0)
    (hq : q =ᶠ[𝓝 x] params s' 0 t' 0)
    (hs' : ContDiffAt ℝ 2 s' x) (hv : ContDiffAt ℝ 3 v x) :
  normC (u x) *ᵥ (cw (p x, j1 u x)).resid (j2 (dConstraint p u q v) x) =
    D (p x, j1 u x)
      (j1 (fun y =>
        normE (u y) *ᵥ fderiv ℝ form.resid (p y, j2 u y) (q y, j2 v y) +
          loadT (u y) (t' y)) x) := by
  let g y := phys (σ y) (u y)
  let k y := vary (σ y) (u y) (v y)
  have hg : ContDiffAt ℝ 3 g x := phys_cd hσ hu
  have hk : ContDiffAt ℝ 3 k x := vary_cd hσ hu hv
  have hd := h.phys_det (σ x)
  have e := ward hp (hs.of_le one_le_two) (hσ.of_le (by decide)) (hu.of_le (by decide)) h
  rw [hf.self_of_nhds, mulVec_zero, j1_vanish hc, map_zero, Pi.zero_apply, map_zero,
    sub_zero, add_zero] at e
  have hz := dvg_fderiv_ein hg hk hd Λ
  rw [← e, mulVec_zero, add_zero] at hz
  refine propagate_aux hp hs hσ hu h (dc_cd hp hs hσ hu h hq hs' hv) ?_ hz ?_
  · have hi : ContDiffAt ℝ 2 (ein Λ) (j2 g x) := ein_cd contDiffAt_const contDiffAt_id hd
    exact (((hi.fderiv_right (m := 1) le_rfl).fun_comp x (j2_cd hg le_rfl)).clm_apply
      (j2_cd hk le_rfl)).differentiableAt one_ne_zero
  · filter_upwards [hp.eventuallyEq_nhds, hs.eventually (by decide),
      hσ.eventually (by decide), hu.eventually (by decide),
      hu.continuousAt.tendsto.eventually (isOpen_good.eventually_mem h),
      hc.eventually_nhds, hf, hq.eventuallyEq_nhds, hs'.eventually (by decide),
      hv.eventually (by decide)]
      with y hp hs hσ hu h hc hf hq hs' hv
    have w := dWard hp (hs.of_le one_le_two) (hσ.of_le (by decide))
      (hu.of_le (by decide)) h hq (hs'.of_le one_le_two) (hv.of_le (by decide))
    rw [hf, mulVec_zero, zero_add, j1_vanish hc, map_zero, zero_add,
      Pi.zero_apply, map_zero, zero_add] at w
    exact eq_sub_iff_add_eq.mp w

end Ward

/-! ## Reduced system identities assembled -/

public theorem makeReducedAPI [GeometryAPI] [CurvatureAPI] [PDE.Ein.Reduction] :
    ReducedAPI where
  exists_clip := clip_compact
  rhs_quad := Reaction.rhs_quad
  rhs_quad_zero := Reaction.rhs_quad_zero
  quad_sym := Reaction.quad_sym
  quad_null := Reaction.quad_null
  cw_affine := Reaction.cw_affine
  xw_affine := Reaction.xw_affine
  D_affine := Reaction.D_affine
  rhs_pulse := Reaction.rhs_pulse
  cw_pulse := Reaction.cw_pulse
  J_affine := Reaction.J_affine
  xw_pulse _ := Reaction.xw_pulse _
  C_phys hs hd hσ hu _ := Chart.C_metric hs hd hσ hu
  resid_phys := Ward.resid_phys
  ward := Ward.ward
  dWard := Ward.dWard
  DB := Ward.DB
  propagate := Ward.propagate
  dPropagate := Ward.dPropagate
  CJ hp hs hσ hu h _ := Chart.variation hp hs hσ hu h
  pullSettings_comp hf hg _ := Chart.compose hf hg
  C_pull hf hd _ := Chart.gauge_pull hf hd
  correction_pull hf hd g _ _ _ := Chart.correction hf hd g
  F_pull := Chart.wave_pull

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.EAlg.Reduced.makeReducedAPI

end Reduced

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg
