module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationGm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CommonEulerDefs
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Static
import Mathlib.Analysis.Real.Pi.Leibniz


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Filter
open scoped _root_.Matrix Topology

section Arch

open GS GS.Gm

/-- Integral Betti mark in Lie coordinates, linearized in ℂ. -/
def markPeriod : ℂ :=
  let w := pr.hom.matrix *ᵥ mark.lift
  dlog ℂ ((Gm ℚ).per (cofIso.hom.matrix.castInt ℂ *ᵥ (fun j => (w j : ℂ)))) / Complex.I

lemma markPeriod_eval : markPeriod = (2 * Real.pi : ℝ) := by
  rw [markPeriod, pr_lift]
  dsimp only
  rw [dlog_cofIso, Int.cast_one, one_mul, mul_div_cancel_right₀ _ Complex.I_ne_zero,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Archimedean period matrix. -/
def per : Matrix Unit Unit ℝ := Matrix.of fun _ _ => markPeriod.re

lemma per_apply (j i) : per j i = 2 * Real.pi := by
  rw [per, Matrix.of_apply, markPeriod_eval, Complex.ofReal_re]

lemma ofReal_per (j i) : (per j i : ℂ) = markPeriod :=
  (congrArg Complex.ofReal (per_apply j i)).trans markPeriod_eval.symm

lemma det_per : per.det = 2 * Real.pi := by rw [Matrix.det_unique, per_apply]

lemma det_per_pos : 0 < per.det := by rw [det_per]; positivity

end Arch

variable (S : Finset Nat.Primes)

/-- Punctured volume using our formula for the indices. -/
def V : ℝ := |per.det| * ∏' p : Nat.Primes, (p.val : ℝ) ^ index S p

/-- Expected real scale relative to period, positive rational. -/
def factor : ℚ := (∏ p ∈ S, euler p) / 8

lemma factor_pos : 0 < factor S :=
  div_pos (Finset.prod_pos fun p _ => euler_pos p) (by decide)

lemma cast_factor_pos : 0 < (factor S : ℝ) := by exact_mod_cast factor_pos S

lemma factor_insert (q : Nat.Primes) (h : q ∉ S) :
    factor (insert q S) = factor S * euler q := by
  rw [factor, factor, Finset.prod_insert h, mul_div_assoc, mul_comm]

lemma index_eq (p) : index S p = padicValRat p (factor S) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [index, factor, Finset.sum_empty, Finset.prod_empty, padicValRat.div
      (by decide) (by decide), padicValRat.one, zero_sub, add_zero]
  | @insert q S h ih =>
    rw [index_insert p q h, ih, factor_insert S q h,
      padicValRat.mul (factor_pos S).ne' (euler_pos q).ne']

lemma log_scale :
    HasSum (fun p => (index S p : ℝ) * Real.log p.val) (Real.log (factor S)) := by
  simp_rw [index_eq]
  exact hasSum_rat_log _ (factor_pos S)

lemma prod_scale :
    ∏' p : Nat.Primes, (p.val : ℝ) ^ index S p = (factor S : ℝ) := by
  have h := (log_scale S).exp
  rw [← Real.exp_eq_exp_ℝ, Real.exp_log (cast_factor_pos S)] at h
  refine (h.congr_fun (fun p => ?_)).tprod_eq
  have := p.prop.pos
  rw [Function.comp_apply, ← Real.log_zpow, Real.exp_log (by positivity)]

lemma finiteSupport_index : Function.HasFiniteSupport (index S) := by
  change ∀ᶠ p in cofinite, index S p = 0
  apply (tendsto_log_primes.eventually (eventually_ge_atTop 1) |>.and
    ((log_scale S).summable.tendsto_cofinite_zero.eventually
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one))).mono
  rintro p ⟨hp, h⟩
  have : |(index S p : ℝ)| < 1 :=
    calc
      _ ≤ |(index S p : ℝ)| * |Real.log p.val| :=
        le_mul_of_one_le_right (abs_nonneg _) (hp.trans (le_abs_self _))
      _ < 1 := by rw [← abs_mul]; exact abs_lt.mpr h
  have : |index S p| < 1 := by exact_mod_cast this
  rw [abs_lt] at this
  omega

lemma V_pos : 0 < V S := by
  rw [V, prod_scale, abs_of_pos det_per_pos]
  exact mul_pos det_per_pos (cast_factor_pos S)

lemma log_V : Real.log (V S) = Real.log |per.det| + Real.log (factor S) := by
  rw [V, prod_scale, abs_of_pos det_per_pos,
    Real.log_mul det_per_pos.ne' (cast_factor_pos S).ne']

lemma V_insert (q : Nat.Primes) (h : q ∉ S) : V (insert q S) = V S * euler q := by
  rw [V, V, prod_scale, prod_scale, factor_insert S q h, Rat.cast_mul, mul_assoc]

lemma V_eq : V S = Real.pi / 4 * ∏ p ∈ S, (euler p : ℝ) := by
  rw [V, prod_scale, abs_of_pos det_per_pos, det_per, factor, Rat.cast_div,
    Rat.cast_prod, Rat.cast_ofNat]
  ring

section Dirichlet

open Polynomial in
/-- Euler polynomial presentation used for punctures.
At 2 uses a dummy zero root. -/
def factors : Euler Nat.Primes := fun p =>
  X - C ((ZMod.χ₄ p.val : ℂ) / p.val)

open Polynomial in
lemma D_zero (p : Nat.Primes) : factors.D p 0 = euler p := by
  rw [Euler.D, factors, Euler.reverse_X_sub_C, neg_zero, Complex.cpow_zero, eval_sub,
    eval_one, eval_mul, eval_C, eval_X, mul_one, euler]
  push_cast
  rfl

def dir : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma dir_apply (a : ZMod 4) : dir a = ZMod.χ₄ a := rfl

lemma dir_ne_one : dir ≠ 1 := by
  intro h
  have h' := dir_apply (-1)
  rw [h, MulChar.one_apply isUnit_one.neg, show ZMod.χ₄ (-1) = -1 by decide] at h'
  norm_num at h'

/-- The Dirichlet L-function with central shift and punctures S. -/
def L (z : ℂ) : ℂ :=
  DirichletCharacter.LFunction dir (1+z) * factors.DS S z

open DirichletCharacter

private def trunc (x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1:ℝ)^k * ((2*k+1 : ℝ)^x)⁻¹

private lemma tendsto_trunc {x : ℝ} (hx : 1 < x) :
    Tendsto (fun n => (trunc x n : ℂ)) atTop (𝓝 (LFunction dir x)) := by
  have hx' : 1 < (x : ℂ).re := hx
  rw [LFunction_eq_LSeries _ hx']
  have hs := (LSeriesSummable_of_one_lt_re dir hx').hasSum
  have hi : Function.Injective (fun k : ℕ => 2*k+1) := fun _ _ h => by dsimp only at h; omega
  apply ((hi.hasSum_iff ?_).mpr hs).tendsto_sum_nat.congr
  · intro n
    rw [trunc, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have he : ZMod.χ₄ (↑(2*k+1 : ℕ)) = (-1)^k := by
      rw [ZMod.χ₄_nat_eq_if_mod_four, _root_.ite_eq_right (by omega)]
      split
      · rw [Even.neg_one_pow (Nat.even_iff.mpr (by omega))]
      · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
    rw [Function.comp_apply, LSeries.term_def, _root_.ite_eq_right (by omega), dir_apply, he,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_cpow (by positivity)]
    push_cast
    rw [div_eq_mul_inv]
  · intro k hk
    have : k % 2 = 0 := by
      by_contra h
      exact hk ⟨k / 2, by dsimp only; omega⟩
    rw [LSeries.term_def, dir_apply, ZMod.χ₄_nat_eq_if_mod_four, _root_.ite_eq_left this]
    simp

private lemma trunc_bounds {x : ℝ} (hx : 1 < x) (k : ℕ) :
    trunc x (2*k) ≤ (LFunction dir x).re ∧
      (LFunction dir x).re ≤ trunc x (2*k+1) ∧
      (LFunction dir x).im = 0 := by
  have ha : Antitone (fun k : ℕ => ((2*k+1 : ℝ)^x)⁻¹) := by
    intro m n h
    dsimp only
    gcongr
  have ht : Tendsto (trunc x) atTop (𝓝 (LFunction dir x).re) :=
    (Complex.continuous_re.tendsto _).comp (tendsto_trunc hx)
  exact ⟨ha.alternating_series_le_tendsto ht k, ha.tendsto_le_alternating_series ht k,
    tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (tendsto_trunc hx))
      (show Tendsto (fun _ => (0:ℝ)) _ _ from tendsto_const_nhds)⟩

private lemma continuous_trunc (n : ℕ) : Continuous (fun x => trunc x n) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul
    ((continuous_const.rpow continuous_id' fun _ => Or.inl (by positivity)).inv₀
      (fun _ => by positivity))

lemma LFunction_one : LFunction dir 1 = (↑(Real.pi / 4) : ℂ) := by
  have hd : Tendsto (trunc 1) atTop (𝓝 (Real.pi / 4)) := by
    unfold trunc
    simpa only [Real.rpow_one, div_eq_mul_inv] using Real.tendsto_sum_pi_div_four
  have he := hd.comp (show Tendsto (fun k => 2*k) atTop atTop from
    tendsto_atTop_mono (fun k => show k ≤ 2*k by omega) tendsto_id)
  have ho := hd.comp (show Tendsto (fun k => 2*k+1) atTop atTop from
    tendsto_atTop_mono (fun k => show k ≤ 2*k+1 by omega) tendsto_id)
  have ht (n : ℕ) : Tendsto (fun x => trunc x n) (𝓝[>] 1) (𝓝 (trunc 1 n)) :=
    ((continuous_trunc n).tendsto 1).mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun x : ℝ => LFunction dir x) (𝓝[>] 1) (𝓝 (LFunction dir 1)) :=
    ((differentiable_LFunction dir_ne_one).continuous.tendsto 1).comp (by
      simpa only [Complex.ofReal_one] using
        (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1)))
  have hr := (Complex.continuous_re.tendsto _).comp hL
  apply Complex.ext
  · rw [Complex.ofReal_re]
    apply le_antisymm
    · apply ge_of_tendsto' ho
      exact fun k => le_of_tendsto_of_tendsto hr (ht _) (eventually_mem_nhdsWithin.mono
        (fun _ hx => (trunc_bounds hx k).2.1))
    · apply le_of_tendsto' he
      exact fun k => le_of_tendsto_of_tendsto (ht _) hr (eventually_mem_nhdsWithin.mono
        (fun _ hx => (trunc_bounds hx k).1))
  · rw [Complex.ofReal_im]
    exact tendsto_nhds_unique_of_eventuallyEq ((Complex.continuous_im.tendsto _).comp hL)
      tendsto_const_nhds (eventually_mem_nhdsWithin.mono (fun _ hx => (trunc_bounds hx 0).2.2))

lemma V_eq_L : (V S : ℂ) = L S 0 := by
  rw [L, add_zero, LFunction_one, V_eq, Complex.ofReal_mul, Complex.ofReal_prod, Euler.DS]
  simp_rw [D_zero, Complex.ofReal_ratCast]

end Dirichlet

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose
