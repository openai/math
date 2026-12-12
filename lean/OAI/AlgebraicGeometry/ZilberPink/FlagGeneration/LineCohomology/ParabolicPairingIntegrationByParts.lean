module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingWirtinger
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Testing a planar flux by a compactly supported bump; integration by parts

Credits as Plan; in particular Mathlib integration by parts on vector spaces.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairing
open Topology Filter Complex
open scoped ContDiff ComplexConjugate

namespace EmbeddingLaw
open MeasureTheory Set
open scoped ComplexOrder

structure Test (f : ℂ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

variable {f g : ℂ → ℂ} (p : ℂ →L[ℝ] ℝ)

lemma outside (b : Bool) {z : ℂ} {c} (h : f =ᶠ[𝓝 z] fun _ => c) :
    z ∉ tsupport (dd b f) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  exact (dd_congr' b h).trans (.of_forall fun _ => dd_const ..)

lemma tsupp (b : Bool) : tsupport (dd b f) ⊆ tsupport f :=
  fun _ => not_imp_not.mp (fun h => outside b (notMem_tsupport_iff_eventuallyEq.mp h))

lemma face {z : ℂ} (h : 0 ≤ z) : star z = z :=
  conj_eq_iff_im.mpr ((nonneg_iff.mp h).2.symm)

lemma mul_real {z : ℂ} (h : star z = z) (w : ℂ) :
    p (z * w) = z.re * p w := by
  obtain ⟨r, rfl⟩ := conj_eq_iff_real.mp h
  rw [← real_smul, map_smul, ofReal_re, smul_eq_mul]

namespace Test

lemma diff (hf : Test f) : Differentiable ℝ f := hf.smooth.differentiable (by simp)

lemma int (hf : Test f) : Integrable f :=
  hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact

lemma sub (hf : Test f) (hg : Test g) : Test (fun x => f x - g x) :=
  ⟨hf.smooth.sub hg.smooth, hf.compact.sub hg.compact⟩

lemma der (hf : Test f) (b) : Test (dd b f) :=
  ⟨dd_smooth' b hf.smooth, hf.compact.mono' ((subset_tsupport _).trans (tsupp b))⟩

lemma mul (hf : Test f) (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ ∞ g x) :
    Test (fun x => f x * g x) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, hf.compact.mul_right (f' := g)⟩
  by_cases hx : x ∈ tsupport f
  · exact hf.smooth.contDiffAt.mul (hg x hx)
  refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  simp [hy]

lemma total (hf : Test f) (b) : (∫ z, dd b f z) = 0 := by
  have ha (v) : Integrable (fun z => fderiv ℝ f z v) :=
    (((hf.smooth.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply
      contDiff_const).continuous).integrable_of_hasCompactSupport (hf.compact.fderiv_apply ..)
  have he (v) : (∫ z, fderiv ℝ f z v) = 0 := by
    simpa using (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun _ => 1) (g := f) (v := v) (μ := volume)
      (by simp) (by simpa using ha v) (by simpa using hf.int)
      (by fun_prop) (fun z _ => hf.diff z))
  simp only [dd, ddL_def, smul_eq_mul]
  rw [integral_const_mul, integral_add (ha _) ((ha _).const_mul _),
    integral_const_mul, he, he]
  ring

lemma parts (hf : Test f) (b) (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ ∞ g x) :
    (∫ z, p (dd b f z * g z)) = -(∫ z, p (f z * dd b g z)) := by
  have hfg := hf.mul hg
  rw [eq_neg_iff_add_eq_zero, ← integral_add, ← map_zero p, ← hfg.total b,
    ← p.integral_comp_comm (hfg.der b).int]
  · congr 1
    funext z
    rw [← map_add]
    by_cases hx : z ∈ tsupport f
    · rw [dd_mul b (hf.diff z) ((hg z hx).differentiableAt (by simp))]
    have hh : z ∉ tsupport (dd b (fun y => f y * g y)) :=
      fun h => hx (tsupport_mul_subset_left (tsupp b h))
    have hn : z ∉ tsupport (dd b f) := fun h => hx (tsupp b h)
    rw [image_eq_zero_of_notMem_tsupport hh, image_eq_zero_of_notMem_tsupport hn,
      image_eq_zero_of_notMem_tsupport hx]
    simp
  · exact p.integrable_comp ((hf.der b).mul (fun z hz => hg z (tsupp b hz))).int
  · exact p.integrable_comp (hf.mul (fun z hz => dd_smooth b (hg z hz))).int

end Test

def flux (p : ℂ →L[ℝ] ℝ) (W f : ℂ → ℂ) : ℝ :=
  ∫ z, p (∂ₘ f z * W z)

variable {W : ℂ → ℂ}

lemma flux_sub (hf : Test f) (hg : Test g)
    (ha : ∀ z ∈ tsupport (∂ₘ f), ContDiffAt ℝ ∞ W z)
    (hb : ∀ z ∈ tsupport (∂ₘ g), ContDiffAt ℝ ∞ W z) :
    flux p W (fun x => f x - g x) = flux p W f - flux p W g := by
  unfold flux
  rw [← integral_sub (p.integrable_comp ((hf.der true).mul ha).int)
    (p.integrable_comp ((hg.der true).mul hb).int)]
  simp_rw [dd_sub true (hf.diff _) (hg.diff _), sub_mul, map_sub]

lemma nonpos (hf : Test f) (hn : 0 ≤ f)
    (hw : ∀ z ∈ tsupport f, ContDiffAt ℝ ∞ W z)
    (hs : ∀ z ∈ tsupport f, 0 ≤ p (∂ₘ W z)) :
    flux p W f ≤ 0 ∧ (∀ z, f z = 1 → 0 < p (∂ₘ W z) → flux p W f < 0) := by
  have ht := hf.mul (fun z hz => dd_smooth true (hw z hz))
  have hpos z : 0 ≤ p (f z * ∂ₘ W z) := by
    by_cases hz : z ∈ tsupport f
    · rw [mul_real p (face (hn z))]
      exact mul_nonneg (nonneg_iff.mp (hn z)).1 (hs z hz)
    simp [image_eq_zero_of_notMem_tsupport hz]
  rw [flux, hf.parts p true hw]
  refine ⟨neg_nonpos.mpr (integral_nonneg hpos), fun z hz hp => neg_neg_of_pos ?_⟩
  exact integral_pos_of_integrable_nonneg_nonzero (x := z)
    (p.continuous.comp' ht.smooth.continuous) (p.integrable_comp ht.int) hpos
    (by simpa [hz] using hp.ne')

def cost (p : ℂ →L[ℝ] ℝ) (f : ℂ → ℂ) : ℝ :=
  ‖p‖ * (∫ z, ‖∂ₘ f z‖) + (∫ z, ‖∂ₚ (∂ₘ f) z‖)

lemma cost_nonneg : 0 ≤ cost p f :=
  add_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
    (integral_nonneg fun _ => norm_nonneg _)

lemma bound (hf : Test f) (hn : 0 ≤ f) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ z ∈ tsupport (∂ₘ f),
      ContDiffAt ℝ ∞ g z ∧ |p (g z)| ≤ ε ∧ ‖W z - ∂ₚ g z‖ ≤ ε) :
    |flux p W f| ≤ cost p f * ε := by
  have hm := hf.der true
  have hg := fun z hz => (h z hz).1
  by_cases hi : Integrable (fun z => p (∂ₘ f z * W z))
  swap
  · rw [flux, integral_undef hi, abs_zero]
    exact mul_nonneg (cost_nonneg p) hε
  rw [cost, add_mul]
  rw [← sub_add_cancel (flux p W f) (flux p (∂ₚ g) f)]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)

  · have hj := p.integrable_comp (hm.mul (fun z hz => dd_smooth false (hg z hz))).int
    rw [flux, flux, ← integral_sub hi hj, ← integral_const_mul, ← integral_mul_const,
      ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le ((hm.int.norm.const_mul ‖p‖).mul_const ε)
    refine .of_forall fun z => ?_
    rw [← map_sub, ← mul_sub]
    refine (p.le_opNorm _).trans ?_
    rw [norm_mul, ← mul_assoc]
    by_cases hz : z ∈ tsupport (∂ₘ f)
    · exact mul_le_mul_of_nonneg_left (h z hz).2.2 (by positivity)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · rw [flux, ← abs_neg, ← hm.parts p false hg, ← Real.norm_eq_abs, ← integral_mul_const]
    apply norm_integral_le_of_norm_le ((hm.der false).int.norm.mul_const ε)
    refine .of_forall fun z => ?_
    rw [mul_real p (dp_dm_real hf.smooth.contDiffAt (.of_forall fun y => face (hn y))),
      Real.norm_eq_abs, abs_mul]
    by_cases hz : z ∈ tsupport (∂ₚ (∂ₘ f))
    · exact mul_le_mul (abs_re_le_norm _) (h z (tsupp false hz)).2.1 (abs_nonneg _) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]

lemma rescale (hf : Test f) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    flux p W f =
      flux p (fun z => r • W (c + r • z)) (fun z => f (c + r • z)) := by
  have h (u : ℂ → ℝ) : (∫ z, u z) = ∫ z, r * (r * u (c + r • z)) := by
    rw [integral_const_mul, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume (fun y => u (c + y)) r (hR := hr.le),
      integral_add_left_eq_self, finrank_real_complex, smul_eq_mul,
      ← mul_assoc, ← sq, mul_inv_cancel_left₀ (by positivity)]
  rw [flux, h, flux]
  congr 1
  funext z
  rw [dd_move true (hf.diff _), smul_mul_assoc, mul_smul_comm, map_smul, map_smul]
  rfl
