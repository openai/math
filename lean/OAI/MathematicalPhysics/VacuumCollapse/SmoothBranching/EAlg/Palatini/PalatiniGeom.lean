module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Tensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Palatini.Palatini
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Palatini geometry

See `Palatini` for notation. Here we substitute the actual Christoffel symbol.
Metric compatibility gives an identity for `mom`, or stationarity with respect
to the connection. And `quad` gives the quadratic part of negative Ricci;
the rest is a pure divergence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Palatini

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix TensorRing.Gen

open _root_.Matrix WJ _root_.Filter
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ∞ω}

/-! ## The densitized inverse metric -/

def toPlain : G →L[ℝ] G := ten.comp dualMat

theorem mat_toPlain (h : G) : mat (toPlain h) = dualMat h :=
  mat_ten_of_isSymm (isSymm_dualMat h)

theorem pair_toPlain (h k : G) : pair (toPlain h) k = h ⬝ᵥ k := by
  rw [dot_eq_sum, ← mat_toPlain]
  rfl

/-- Contravariant density in plain entries rather than dual coordinates. -/
def hdens (g : G) : G := toPlain (dens g)

theorem mat_hdens (g : G) : mat (hdens g) = dvol g • (mat g)⁻¹ := by
  rw [hdens, mat_toPlain, dens, map_smul,
    dualMat_dualTen_of_isSymm (isSymm_mat g).inv]

theorem hdens_cd {g : E → G} {x : E}
    (hg : ContDiffAt ℝ n g x) (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => hdens (g y)) x :=
  toPlain.contDiff.contDiffAt.comp x (dens_cd hg h)

theorem fderiv_hdens {g : G} (hg : (mat g).det ≠ 0) (h : G) :
    fderiv ℝ hdens g h = toPlain (fderiv ℝ dens g h) := by
  have dd : DifferentiableAt ℝ dens g :=
    (dens_cd (n := 1) contDiffAt_id hg).differentiableAt (by decide)
  exact DFunLike.congr_fun (toPlain.hasFDerivAt.comp g dd.hasFDerivAt).fderiv h

theorem mat_fderiv_hdens {g : G} (hg : (mat g).det ≠ 0) (h : G) :
    mat (fderiv ℝ hdens g h) =
      -(dvol g • ((mat g)⁻¹ * mat (rev g h) * (mat g)⁻¹)) := by
  rw [fderiv_hdens hg, mat_toPlain, fderiv_dens hg, dewitt_mulVec,
    smul_smul, neg_mul, mul_inv_cancel₀ two_ne_zero, neg_one_smul,
    map_neg, dualMat_raise]

theorem hdens_lorenz {g : G} (hg : (mat g).det ≠ 0) (h : G) (ζ : X) :
    mat (fderiv ℝ hdens g h) *ᵥ ζ =
      -(dvol g • ((mat g)⁻¹ *ᵥ lorenz g ζ *ᵥ h)) := by
  rw [mat_fderiv_hdens hg, neg_mulVec, smul_mulVec, lorenz_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec]

theorem div_hdens {g : Jet1 G} (hg : (mat g.1).det ≠ 0) :
    (fun j => ∑ i, fderiv ℝ hdens g.1 (g.2 i) (ix i j)) =
      -(dvol g.1 • ((mat g.1)⁻¹ *ᵥ ∑ i, lorenz g.1 (Pi.single i 1) *ᵥ (g.2 i))) := by
  rw [mulVec_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
  simp only [← hdens_lorenz hg, mulVec_single_one]
  funext j
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ix_swap]
  rfl

/-! ## Affine variable -/

def sliceL (k : Ix) : Conn ℝ →L[ℝ] G :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => slice A k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def uncurryL : Mat 4 10 →L[ℝ] Conn ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A p => A p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Christoffel symbol in connection coordinates. -/
def ch (g : Jet1 G) : Conn ℝ := fun p => chr g p.1 p.2

/-- Trace-adjusted Christoffel symbol. -/
def gamma (g : Jet1 G) : Conn ℝ := aff (ch g)

theorem ch_cd {g : E → Jet1 G} {x : E}
    (hg : ContDiffAt ℝ n g x) (h : (mat (g x).1).det ≠ 0) :
    ContDiffAt ℝ n (fun y => ch (g y)) x :=
  uncurryL.contDiff.contDiffAt.comp x (chr_cd hg h)

theorem gamma_cd {g : E → Jet1 G} {x : E}
    (hg : ContDiffAt ℝ n g x) (h : (mat (g x).1).det ≠ 0) :
    ContDiffAt ℝ n (fun y => gamma (g y)) x :=
  (linL (R := ℝ) affCoeff).contDiff.contDiffAt.comp x (ch_cd hg h)

theorem traceA_ch (g : Jet1 G) (i : Ix) :
    traceA (ch g) i = tr g.1 (g.2 i) / 2 := by
  simp only [traceA, ch, chr_ix, tr_eq]
  tensor_ring! [(isSymm_mat g.1).inv.apply]

theorem gamma_ix (g : Jet1 G) (k i j : Ix) :
    gamma g (k, ix i j) =
      chr g k (ix i j) -
        1/2 * (delta k i * (tr g.1 (g.2 j) / 2) + delta k j * (tr g.1 (g.2 i) / 2)) := by
  rw [gamma, aff_ix, traceA_ch, traceA_ch, smul_eq_mul]
  rfl

/-! ## Compatibility -/

private theorem compatibility_alg (g : Jet1 G) (k i j : Ix) :
    (∑ l, ((mat g.1)⁻¹ i l * ch g (j, ix l k) + (mat g.1)⁻¹ j l * ch g (i, ix l k))) =
      ((mat g.1)⁻¹ * mat (g.2 k) * (mat g.1)⁻¹) i j := by
  have sym (a b c : Ix) : g.2 a (ix b c) = g.2 a (ix c b) := by rw [ix_swap]
  simp only [ch, chr_ix, Matrix.mul_apply, mat_apply]
  tensor_ring! [sym, (isSymm_mat g.1).inv.apply]

theorem compatibility {g : Jet1 G} (hg : (mat g.1).det ≠ 0) (k : Ix) :
    slice (mom (hdens g.1) (gamma g)) k = -(fderiv ℝ hdens g.1 (g.2 k)) := by
  apply ten_ext
  intro i j
  rw [slice, gamma, mom_aff, traceA_ch, ← mat_apply (-_),
    map_neg, mat_fderiv_hdens hg, neg_neg]
  simp only [← mat_apply, mat_hdens, rev, map_sub, map_smul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, inv_mul_mat hg,
    one_mul, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [← compatibility_alg]
  tensor_ring!

/-- The stationarity relation in dual density coordinates. -/
theorem stationary {g : Jet1 G} (hg : (mat g.1).det ≠ 0) (T : Conn ℝ) :
    2 * (dens g.1 ⬝ᵥ quad (gamma g) T) =
      -∑ i, fderiv ℝ dens g.1 (g.2 i) ⬝ᵥ slice T i := by
  rw [← pair_toPlain, ← hdens, ← pair_mom, pair3, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [compatibility hg, fderiv_hdens hg, ← map_neg, pair_toPlain, neg_dotProduct]

theorem compatibility_j1 {g : X → G} {x : X} (hg : DifferentiableAt ℝ g x)
    (hx : (mat (g x)).det ≠ 0) (k : Ix) :
    slice (mom (hdens (g x)) (gamma (j1 g x))) k =
      -(pd k (fun y => hdens (g y)) x) := by
  have dd : DifferentiableAt ℝ hdens (g x) :=
    (hdens_cd (n := 1) contDiffAt_id hx).differentiableAt (by decide)
  rw [pd_fun_comp dd hg]
  exact compatibility (g := j1 g x) hx k

/-! ## Ricci -/

private def expand : Conn ℝ →L[ℝ] T3 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A k i j => A (k, ix i j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Symmetrized algebraic Ricci formula on a torsion-free connection jet. -/
private theorem ricci_alg (C : Conn ℝ) (D : Ix → Conn ℝ) (i j : Ix) :
    let R (a b : Ix) : ℝ :=
      ∑ k : Ix, (expand (D k) k b a - expand (D b) k k a +
        ∑ l, (expand C k k l * expand C l b a - expand C k b l * expand C l k a))
    (R i j + R j i) / 2 =
      (∑ k : Ix, aff (D k) (k, ix i j)) - quad (aff C) (aff C) (ix i j) := by
  have e (A : Conn ℝ) (k a b : Ix) : expand A k a b = A (k, ix a b) := rfl
  simp only [e, quad_aff, traceA, aff_ix, delta, smul_eq_mul]
  have sym (l k a b : Ix) : D l (k, ix a b) = D l (k, ix b a) := conn_symm (D l) ..
  tensor_ring! [conn_symm C, sym]

/-- Symmetric Ricci is divergence minus a connection square. -/
theorem ricci {g : X → G} {x : X} (hg : ContDiffAt ℝ 2 g x)
    (hx : (mat (g x)).det ≠ 0) (i j : Ix) :
    (Coord.ricci (fun y => mat (g y)) x i j +
      Coord.ricci (fun y => mat (g y)) x j i) / 2 =
    (∑ k, pd k (fun y => slice (gamma (j1 g y)) k) x (ix i j)) -
      quad (gamma (j1 g x)) (gamma (j1 g x)) (ix i j) := by
  let C (y : X) := ch (j1 g y)
  have dc : DifferentiableAt ℝ C x :=
    (ch_cd (j1_cd (m := 1) hg (by decide)) hx).differentiableAt (by decide)
  have ev : Coord.christ (fun y => mat (g y)) =ᶠ[𝓝 x] fun y => expand (C y) := by
    filter_upwards [hg.eventually (by decide)] with y hy
    funext k a b
    exact (chr_j1 (hy.differentiableAt (by decide)) k a b).symm
  have d (k : Ix) : pd k (Coord.christ (fun y => mat (g y))) x =
      expand (pd k C x) :=
    (ev.pd k).eq_of_nhds.trans (pd_clm_comp expand dc)
  have a (k : Ix) : pd k (fun y => slice (gamma (j1 g y)) k) x =
      slice (aff (pd k C x)) k :=
    pd_clm_comp (i := k) ((sliceL k).comp (linL affCoeff)) dc
  simp only [Coord.ricci, of_apply, Coord.riemannUp, ev.eq_of_nhds, d, a]
  exact ricci_alg (C x) (fun k => pd k C x) i j

/-! ## Principal matrices and momenta -/

theorem gamma_slice {g : Jet1 G} (hg : (mat g.1).det ≠ 0) (i : Ix) :
    slice (gamma g) i =
      ∑ j, (2⁻¹ : ℝ) •
        ((symGauge (Pi.single j 1) *ᵥ lorenz g.1 (Pi.single i 1) *ᵥ g.2 j) -
          (mat g.1)⁻¹ i j • g.2 j) := by
  apply ten_ext
  intro a b
  simp only [slice, gamma_ix, chr_ix, delta, Finset.sum_apply, Pi.smul_apply,
    Pi.sub_apply, symGauge_ix, lorenz_formula hg, mulVec_single_one, Pi.single_apply,
    smul_eq_mul]
  simp only [mulVec, dotProduct, mat_apply, col_apply]
  tensor_ring! [(isSymm_mat g.1).inv.apply]

theorem moms_snd_gamma {g : Jet1 G} (hg : (mat g.1).det ≠ 0) (lam : ℝ) (i : Ix) :
    (moms lam g).2 i = fderiv ℝ dens g.1 (slice (gamma g) i) := by
  rw [moms_snd, fderiv_dens hg, gamma_slice hg, mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_smul, smul_smul, neg_mul, mul_inv_cancel₀ two_ne_zero, neg_one_smul,
    mulVec_sub, neg_sub, mulVec_smul, einA, sub_mulVec, smul_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec]

theorem moms_snd_dot {g : Jet1 G} (hg : (mat g.1).det ≠ 0) (lam : ℝ) (i : Ix) (v : G) :
    v ⬝ᵥ (moms lam g).2 i = fderiv ℝ dens g.1 v ⬝ᵥ slice (gamma g) i := by
  rw [moms_snd_gamma hg]
  rw [fderiv_dens hg, fderiv_dens hg, dotProduct_smul, smul_dotProduct, dot_mv,
    (dewitt_sym hg).eq]

theorem lag_palatini {g : Jet1 G} (hg : (mat g.1).det ≠ 0) (lam : ℝ) :
    lag lam g =
      (∑ i, fderiv ℝ dens g.1 (g.2 i) ⬝ᵥ slice (gamma g) i) +
      dens g.1 ⬝ᵥ quad (gamma g) (gamma g) + 2 * lam * dvol g.1 := by
  have e (i : Ix) :
      ∑ j, g.2 i ⬝ᵥ (einA g.1 i j *ᵥ g.2 j) =
      fderiv ℝ dens g.1 (g.2 i) ⬝ᵥ slice (gamma g) i := by
    rw [← dotProduct_sum, ← moms_snd lam, moms_snd_dot hg]
  simp only [lag, e]
  linear_combination - (stationary hg (gamma g)) / 2

section

variable {I J K R : Type} [Fintype I] [Fintype J]
  [NormedCommRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

def bilL (B : K → I × J → ℝ) :
    (I → R) →L[ℝ] (J → R) →L[ℝ] (K → R) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x =>
        LinearMap.toContinuousLinearMap
          { toFun := bil B x, map_add' := bil_add_right B x
            map_smul' := fun _ _ => bil_smul_right B .. }
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => bil_add_left B ..
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => bil_smul_left B .. }

theorem bilL_apply (B : K → I × J → ℝ) (x : I → R) (y : J → R) :
    bilL (R := R) B x y = bil B x y := rfl

end

def quadL : Conn ℝ →L[ℝ] Conn ℝ →L[ℝ] G := bilL quadCoeff

theorem quadL_apply (A T : Conn ℝ) : quadL A T = quad A T := bilL_apply quadCoeff A T

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Palatini
