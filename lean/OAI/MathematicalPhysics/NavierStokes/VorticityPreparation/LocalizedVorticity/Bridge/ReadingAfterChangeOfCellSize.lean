module

public import OAI.Analysis.VectorCalculus.Dipole
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Basic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.LimitingProfile
import OAI.Analysis.VectorCalculus.Identities
import OAI.Analysis.VectorCalculus.Volume
import OAI.Tactic.TinyLinarith.SmallLinearGoals
import OAI.Analysis.Calculus.JetBounds.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.Calculus.JetBounds.Basic


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity.Bridge
open Metric _root_.MeasureTheory
open scoped FastNormed FastVector ComplexConjugate

/-- Packet model on receipt after compression and heat. -/
def shape (d : C3) : VF := fun x =>
  cross (ofRealVec ℂ (grad (gaussianKernel (1 : ℝ)) x)) d

/-- Scalar response to a dipole d. -/
def response (d : C3) : ℂ := readChi (shape d)

def shrink (F : ℝ) (f : VF) : VF := fun x => f (F • x)

theorem readChi_err {f g : VF} {B : ℝ} (hf : Continuous f) (hg : Continuous g)
    (e : SupLe (f - g) (10 * B)) : ‖readChi f - readChi g‖ ≤ readCost * B := by
  rw [← readChi_sub hf hg]
  refine (norm_readChi_le _ (fun _ _ => e _)).trans ?_
  rw [readCost, mul_comm 10 (1 + _), mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) e.nonneg

section

theorem grad_gauss_one (x : R3) :
    grad (gaussianKernel (1 : ℝ)) x = gaussianKernel (1 : ℝ) x • (-1 / 2 : ℝ) • x := by
  ext i
  rw [grad_apply, partialDeriv_gaussianKernel, mul_one, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div (-1) _ (x i), neg_one_mul]
  exact mul_comm ..

theorem shape_unit : shape (unitVec 0) = template := by
  funext x
  rw [shape, ← ofRealVec_unitVec, cross_ofRealVec, grad_gauss_one, template,
    axial_eq, cross_smul_left, cross_smul_left]

private theorem jets (x : R3) : JetBoundAt 2 1 1 (gaussianKernel (1 : ℝ)) x 3 :=
  (jetAt_gauss_one 2 x).weaken ((Real.exp_le_exp.mpr (sub_le_self _ (by positivity))).trans
    Real.exp_one_lt_three.le)

theorem shape_cont (d) : Continuous (shape d) := by
  have h : ContDiff ℝ 1 (shape d) :=
    contDiff_cross ((ofRealVec ℂ).contDiff.comp
      (contDiff_grad (contDiff_gaussianKernel _) (by decide))) contDiff_const
  exact h.continuous

theorem shape_sup (d) : SupLe (shape d) (10 * ‖d‖) := by
  intro x
  refine (norm_cross_le ..).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [norm_ofRealVec, norm_grad_real]
  exact ((jets x).fderiv_le zero_lt_one (by decide)).trans (by norm_num)

theorem shape_smul (c : ℂ) (d) : shape (c • d) = c • shape d :=
  funext fun _ => cross_smul_right ..

theorem response_unit : response (unitVec 0) = 1 := by
  rw [response, shape_unit, readChi_template]

theorem response_bound (d e) : ‖response d - response e‖ ≤ readCost * ‖d - e‖ := by
  have h : shape d - shape e = shape (d - e) :=
    funext fun _ => (cross_sub_right ..).symm
  exact readChi_err (shape_cont d) (shape_cont e) (h.symm ▸ shape_sup _)

variable {r F B : ℝ} {f : VF}

private theorem heat_shape (hr : 0 ≤ r) (hp : IsPacket r f) (hb : SupLe f B) :
    SupLe (heat (1 : ℝ) f - shape (dipole f)) (32 * r ^ 5 * B) := by
  intro x
  let G : R3 → ℝ := gaussianKernel 1
  have h : heat (1 : ℝ) f x = ∫ y, G (x - y) • f y := by
    rw [heat, ite_eq_right one_ne_zero]
    change ∫ y, G y • f (x - y) = _
    rw [← integral_sub_left_eq_self _ _ x]
    simp
  let l := fderiv ℝ G x
  have hc : ContDiff ℝ 1 f := hp.smooth.of_le (by decide)
  have e : (∫ y, l y • f y) = -shape (dipole f) x := by
    rw [shape, cross_skew, neg_neg, ← first_moment hc hp.compact hp.div]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [dot_ofRealVec, dot_grad_real]
    exact (IsScalarTower.algebraMap_smul ℂ _ _).symm
  have int (g : R3 → ℝ) (hg : Continuous g) : Integrable (fun y => g y • f y) :=
    (hg.smul hp.cont).integrable_of_hasCompactSupport hp.compact.smul_left
  have main : (∫ y, (G (x - y) - (G x - l y)) • f y) =
      (heat (1 : ℝ) f - shape (dipole f)) x := by
    have c : Continuous fun y => G (x - y) :=
      (contDiff_gaussianKernel _).continuous.comp (by fun_prop)
    simp only [sub_smul]
    have i := int (fun _ => G x) continuous_const
    have j := int _ l.continuous
    have k : Integrable (fun y => G x • f y - l y • f y) := i.sub j
    rw [integral_sub (int _ c) k, integral_sub i j, e, ← h, integral_smul,
      integral_eq_zero_of_coordDivergence hc hp.compact hp.div, smul_zero, zero_sub, neg_neg]
    rfl
  rw [← main, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := closedBall 0 r) (fun y hy => by
      rw [hp.supp (lt_of_not_ge (fun h => hy (mem_closedBall_zero_iff.mpr h))), smul_zero])]
  refine (norm_integral_closedBall_le (C := 3 * r ^ 2 * B) hr ?_).trans ?_
  · intro y hy
    have b := mem_closedBall_zero_iff.mp hy
    rw [norm_smul]
    refine mul_le_mul ?_ (hb y) (norm_nonneg _) (by positivity)
    have hjet : JetBoundOn (1 + 1) 1 1 G (segment ℝ x (x + -y)) 3 := fun _ _ => jets _
    have t := hjet.taylor_le zero_lt_one
    rw [taylorApprox_one, map_neg, norm_neg, div_one, ← sub_eq_add_neg, ← sub_eq_add_neg] at t
    exact t.trans (by gcongr)
  · pay [hb.nonneg, hr]

theorem isPacket_shrink (hF : 0 < F) (hp : IsPacket r f) : IsPacket (r / F) (shrink F f) where
  toSol := hp.toSol.comp_smul _
  supp {_} hx := hp.supp (by rwa [norm_smul, Real.norm_of_nonneg hF.le,
    ← div_lt_iff₀' hF])

theorem heat_shrink (hF : 0 < F) (hr : 0 ≤ r) (hp : IsPacket r f) (hb : SupLe f B) :
    SupLe (F ^ 4 • heat (1 : ℝ) (shrink F f) - shape (dipole f))
      (32 * r ^ 5 * F⁻¹ * B) := by
  have t : 0 < F ^ 4 := by positivity
  have d : ((F ^ 4 : ℝ) : ℂ) • dipole (shrink F f) = dipole f := by
    have e : dipole (shrink F f) = (F ^ 4)⁻¹ • dipole f := by
      unfold shrink
      simpa using dipole_dilate f (inv_pos.mpr hF)
    rw [e, Complex.coe_smul, smul_inv_smul₀ t.ne']
  have h := (heat_shape (by positivity) (isPacket_shrink hF hp) (fun _ => hb _)).smul
    ((F ^ 4 : ℝ) : ℂ)
  rw [smul_sub, ← shape_smul, d, Complex.norm_of_nonneg t.le, Complex.coe_smul] at h
  exact h.mono (by pay [hr, hF, hb.nonneg])

theorem read_shape {N : ℝ} {k : Register} (hk : k.Good N) (d) :
    ‖k.read (shape d) - response d‖ ≤ N ^ (-10 : ℝ) * (10 * ‖d‖) :=
  hk.read_close (shape_cont d) (shape_sup d)

/-! ## Peer cell -/

def peer (k : Register) (F : ℝ) : ℝ := (k.read (shrink F k.profile)).re

theorem peer_real {N : ℝ} {k : Register} (hk : k.Good N) (F : ℝ) :
    (peer k F : ℂ) = k.read (shrink F k.profile) := by
  refine Complex.conj_eq_iff_re.mp ?_
  rw [← hk.read_conj]
  exact congrArg k.read (funext fun x => hk.real _)

open Filter

theorem peer_lower (F) (hF : 0 < F) :
    ∀ᶠ N in atTop, ∀ k : Register, k.Good N → N⁻¹ ≤ peer k F := by
  let V : R3 → C3 := shrink F template
  have v : Continuous V := contDiff_template.continuous.comp (by fun_prop)
  have hv : 0 < (readChi V).re := by
    rw [readChi_re v, ← neg_neg (∫ _, _), neg_pos, ← integral_neg]
    simp_rw [← mul_neg]
    refine chi_strict (by fun_prop) fun x hx => neg_pos.mpr (template_one_neg ?_)
    have h : 0 < x 2 := by linarith only [(abs_lt.mp (chi_support hx).2.2).1]
    exact mul_pos hF h
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 10 by norm_num)).const_mul
    (10 + ∫ x, |chi x|)
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds (half_pos hv)),
    tendsto_inv_atTop_zero.eventually (ge_mem_nhds (half_pos hv))] with N hn hi k hk
  let U := shrink F k.profile
  have u : Continuous U := hk.smooth.continuous.comp (by fun_prop)
  have e : ‖k.read U - readChi V‖ ≤ (readChi V).re / 2 := by
    refine le_trans ?_ hn
    rw [add_mul, mul_comm 10]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (readChi U) _).trans
      (add_le_add (hk.read_close u (fun _ => hk.bd _)) ?_)
    rw [← readChi_sub u v]
    exact norm_readChi_le _ (fun _ _ => hk.profile_close _)
  have h' := (Complex.abs_re_le_norm _).trans e
  rw [Complex.sub_re] at h'
  change |peer k F - (readChi V).re| ≤ _ at h'
  tiny_linarith only [(abs_le.mp h').1, hi]

end

/-! ## Calibration vocabulary -/

open Set
open scoped Topology
namespace Mag
open Filter

structure Close (d : C3) (z : R3) (f : VF) (ε : ℝ) : Prop where
  bound : SupLe f 20
  model : SupLe (f - shift z (shape d)) ε
  dip : ‖dipole f - d‖ ≤ ε
  read : ‖readChi f - readChi (shift z (shape d))‖ ≤ ε
  dipRead : ‖response (dipole f) - response d‖ ≤ ε

theorem Close.mono {d z f ε ε'} (h : Close d z f ε) (hle : ε ≤ ε') : Close d z f ε' :=
  ⟨h.bound, h.model.mono hle, h.dip.trans hle, h.read.trans hle, h.dipRead.trans hle⟩

def cost (N : ℝ) : ℝ := (Real.log N) ^ (-0.1 : ℝ)

theorem cost_tendsto : Tendsto cost atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (show (0 : ℝ) < 0.1 by norm_num)).comp Real.tendsto_log_atTop

def offset : ℝ := readCost⁻¹ / 100000

theorem offset_mem : offset ∈ Ioo 0 0.01 := by
  unfold offset
  constructor <;> pay [ten_le_readCost]

theorem offset_ok {z} (h : ‖z‖ ≤ offset) :
    ‖readChi (shift z (shape (unitVec 0))) - 1‖ ≤ 0.0001 := by
  rw [shape_unit, ← readChi_template]
  have c := contDiff_template.continuous
  have c' : Continuous (shift z template) := c.comp (by fun_prop)
  have lip (x y) : ‖template x - template y‖ ≤ 10 * ‖x - y‖ :=
    JetBoundOn.norm_sub_le_unit (fun _ _ => jetAt_template 1 _) le_rfl convex_univ
      (mem_univ _) (mem_univ _)
  refine (readChi_err (B := ‖z‖) c' c (fun x => by simpa [shift] using lip (x - z) x)).trans ?_
  unfold offset at h
  pay [h, ten_le_readCost]

end Mag
end VorticityPreparation.LocalizedVorticity.Bridge

end

end OAI.MathematicalPhysics.NavierStokes
