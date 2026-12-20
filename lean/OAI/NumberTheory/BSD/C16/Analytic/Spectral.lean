module

public import OAI.NumberTheory.BSD.C16.Analytic.Lap
public import OAI.NumberTheory.HeckeWeil.E1.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import OAI.NumberTheory.HeckeWeil.E1.Digamma
import Mathlib.Analysis.PSeries

/-!
Explicit formula with ramp test, on the spectral side. Use RH
and Hadamard's difference formula at positive integers and their
reflections to identify the Laplace moments of the zero sum. The
noncentral zero kernel is uniformly bounded by inverse height
squared, summable; the central term gives the quadratic growth. The
archimedean terms are similarly harmless after linear renormalization.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C16.Analytic

open HeckeWeil.E1
open Complex Filter Topology

/-- Hypotheses on the centered entire function. -/
public structure Spectral (X : ℂ → ℂ) (a : ℕ) : Prop where
  diff : Differentiable ℂ X
  growth : SmallGrowth X
  fe : ∃ w : ℂ, w ≠ 0 ∧ ∀ z, X (-z) = w * X z
  line : ∀ z, X z = 0 → z.re = 0
  center : analyticOrderNatAt X 0 = a

namespace Spectral

variable {X : ℂ → ℂ} {a : ℕ} (H : Spectral X a)
include H

theorem nz (z : ℂ) (hz : z.re ≠ 0) : X z ≠ 0 :=
  fun h => hz (H.line z h)

theorem entire : Entire X :=
  ⟨H.diff, 1, H.nz 1 (by simp)⟩

theorem odd (z : ℂ) : logDeriv X (-z) = -logDeriv X z := by
  obtain ⟨w,hw,h⟩ := H.fe
  rw [← logDeriv_const_mul z w hw,
    ← show X ∘ (fun z => -z) = _ from funext h, logDeriv_comp (H.diff _) (by fun_prop)]
  simp

theorem hadamard {s : ℝ} (hs : 0 < s) :
    HasSum (fun r : Root X => s/(s^2+r.val.im^2)) (logDeriv X s).re := by
  let d (R : ℝ) := H.entire.disk s (4*R)
  have hc : Tendsto d atTop atTop :=
    (H.entire.tendsto_disk _).comp (tendsto_id.const_mul_atTop (by norm_num))
  have hm : Monotone (fun t : Finset (Root X) => ∑ r ∈ t, s/(s^2+r.val.im^2)) :=
    fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg h (by intros; positivity)
  apply (tendsto_iff_tendsto_subseq_of_monotone hm hc).mpr
  have h := H.entire.approx H.growth (H.nz s hs.ne') (H.nz (-s) (by simpa using hs.ne'))
  rw [H.odd] at h
  have h' := (continuous_re.continuousAt.tendsto.comp h).div_const 2
  rw [sub_re, neg_re, show ((logDeriv X s).re - -_) / 2 = (logDeriv X s).re by ring] at h'
  refine h'.congr (fun R => ?_)
  simp only [Function.comp_apply, re_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  simp [inv_re, normSq_apply, H.line _ r.zero]
  ring

theorem summable : Summable (fun r : Root X => 2 / r.val.im^2) := by
  apply ((H.hadamard one_pos).summable.mul_left 4).of_norm_bounded_eventually
  filter_upwards [(H.entire.disk 0 1).finite_toSet.compl_mem_cofinite] with r hr
  have h : 1 < ‖r.val‖ := by simpa [H.entire.mem_disk] using hr
  have h' : ‖r.val‖^2 = r.val.im^2 := by
    rw [Complex.sq_norm, normSq_apply, H.line _ r.zero]; ring
  rw [Real.norm_eq_abs, ← h', abs_of_nonneg (by positivity)]
  field_simp (disch := cash); cash

def residual (X : ℂ → ℂ) (x : ℝ) : ℝ :=
  ∑' r : Root X, zeroKernel r.val.im x

theorem residual_bound :
    ∃ C, ∀ x, 0 ≤ x → |residual X x| ≤ C :=
  ⟨_, fun _ hx => bound_series H.summable (fun _ _ _ => bound_zero _ _) hx⟩

theorem lap_residual {n : ℕ} (hn : 2 ≤ n) :
    Lap n (residual X) ((logDeriv X (n+1)).re - a * (1/((n:ℝ)+1))) := by
  classical
  let := H.entire.countable
  let s : ℝ := n+1
  have hs : 0 < s := by unfold s; positivity
  let central (r : Root X) : ℝ := if r.val = 0 then 1/s else 0
  have hc : HasSum central (a * (1/s)) := by
    rw [← H.center, ← Root.card_atVal, ← nsmul_eq_mul, ← Finset.sum_const,
      Finset.sum_congr rfl (g := central) (by intro r hr; simp [central, Root.mem_atVal.mp hr])]
    exact hasSum_sum_of_ne_finset_zero (fun _ hr => ite_eq_right (mt Root.mem_atVal.mpr hr))
  rw [← show (s:ℂ) = n+1 by unfold s; push_cast; rfl,
    ← ((H.hadamard hs).sub hc).tsum_eq]
  refine Lap.series ?_ H.summable (fun _ _ _ => bound_zero _ _)
  intro r
  unfold central
  split
  next h =>
    rw [h, zero_im, show zeroKernel 0 = (fun _ => 0 * (1:ℝ)) by ext; simp [zeroKernel]]
    exact ((Lap.one n).smul 0).reval (by cash)
  next h =>
    rw [sub_zero]
    exact lap_zero hn (fun hi => h (ext (H.line _ r.zero) hi))

end Spectral

namespace Arch

def d (r b : ℝ) (k : ℕ) := (b+k)/r

def shift (r b : ℝ) (k : ℕ) := r/(1+k)-1/d r b k

def offset (r b : ℝ) := r * (logDeriv Gamma 1).re + ∑' k, shift r b k

def residual (r b x : ℝ) := ∑' k, archKernel (d r b k) x

variable {r b : ℝ} (hr : 1/4 ≤ r) (hb : 0 < b)
include hr hb

theorem d_pos (k : ℕ) : 0 < d r b k := by
  unfold d; have : 0 < r := by cash
  positivity

theorem summable : Summable (fun k => 1 / d r b k ^ 2) := by
  apply ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (r^2)).of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), d, div_pow,
    one_div_div, mul_one_div]
  gcongr; cash

theorem residual_bound :
    ∃ C, ∀ x, 0 ≤ x → |residual r b x| ≤ C :=
  ⟨_, fun _ hx => bound_series (summable hr hb)
    (fun _ _ => bound_arch (d_pos hr hb _)) hx⟩

theorem shift_sum : Summable (shift r b) := by
  apply ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left
    |r*(b-1)|).of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [shift, d, one_div_div,
    show r/(1+k)-r/(b+k) = r*(b-1)/((1+k)*(b+k)) by field_simp; ring,
    Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < (1+k)*(b+k)),
    mul_one_div, sq]
  gcongr <;> cash

theorem series {s : ℝ} (hs : 2 ≤ s) :
    HasSum (fun k => 1/d r b k - 1/(s+d r b k))
      (r * (logDeriv Gamma (r*s+b)).re - offset r b) := by
  have hz : 1/2 ≤ (r*(s:ℂ)+b).re := by simp; cash
  have h := ((reCLM.hasSum (digamma_series hz).1).mul_left r).sub
    (shift_sum hr hb).hasSum
  rw [reCLM_apply, sub_re, mul_sub, sub_sub] at h
  refine h.congr_fun (fun k => ?_)
  rw [show reCLM ((1+(k:ℂ))⁻¹ - ((r:ℂ)*s+b+k)⁻¹) =
    (1+(k:ℝ))⁻¹ - (r*s+b+k)⁻¹ from by
      rw [← ofReal_re ((1+(k:ℝ))⁻¹ - (r*s+b+k)⁻¹)]
      push_cast; rfl,
    shift, show 1/(s+d r b k) = r*(r*s+b+k)⁻¹ from by
      rw [show s+d r b k = (r*s+b+k)/r by unfold d; cash, one_div_div, div_eq_mul_inv]]
  ring

theorem lap_residual {n : ℕ} (hn : 2 ≤ n) :
    Lap n (residual r b) (r * (logDeriv Gamma (r*(n+1)+b)).re - offset r b) := by
  rw [← show (((n:ℝ)+1:ℝ):ℂ) = n+1 by push_cast; rfl,
    ← (series hr hb (by exact_mod_cast (by omega : 2 ≤ n+1))).tsum_eq]
  exact Lap.series (fun k => lap_arch hn (d_pos hr hb k)) (summable hr hb)
    (fun _ _ => bound_arch (d_pos hr hb _))

end Arch

/-- Logarithmic derivative completion identity needed only on the real
ray `s ≥ 3`. The term `tone` represents the Euler sum there. -/
@[expose] public def Expansion (X : ℂ → ℂ) (P : ℝ) (tone : ℂ → ℂ) : Prop :=
  ∃ c r b : ℝ, 1/4 ≤ r ∧ 0 < b ∧ ∀ s : ℝ, 3 ≤ s →
    (logDeriv X s).re = c + r * (logDeriv Gamma ((r:ℂ)*s+b)).re +
      P * (1/(s-1/2) + 1/(s+1/2)) - (tone s).re

/-- Explicit formula for the ramp. -/
@[expose] public def AsymptoticRamp (a : ℕ) (P : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, ∀ x : ℝ, 0 ≤ x →
    |F x - (P * (4*(Real.exp (x/2)+Real.exp (-x/2))) - a * (x^2/2) + c*x)| ≤ C

public theorem Spectral.asymptotic {X : ℂ → ℂ} {a : ℕ} (H : Spectral X a)
    {P : ℝ} {tone : ℂ → ℂ} (he : Expansion X P tone)
    {F : ℝ → ℝ} (hF : ∀ n : ℕ, 2 ≤ n → Lap n F (tone (n+1)).re) :
    AsymptoticRamp a P F := by
  obtain ⟨c,r,b,hr,hb,he⟩ := he
  obtain ⟨C,hC⟩ := H.residual_bound
  obtain ⟨D,hD⟩ := Arch.residual_bound hr hb
  refine ⟨c + Arch.offset r b, C+D+8*|P|, ?_⟩
  intro x hx
  have eq : F x = (c + Arch.offset r b)*x + Arch.residual r b x +
      P * poleKernel x - a * (x^2/2) - residual X x := by
    refine Lap.unique (g := fun x => (c + Arch.offset r b)*x + Arch.residual r b x +
      P * poleKernel x - a * (x^2/2) - residual X x) ?_ hx
    intro n hn
    refine ⟨_,hF n hn,?_⟩
    apply (((((Lap.linear hn).smul _).add (Arch.lap_residual hr hb hn)).add
      ((lap_pole hn).smul _)).sub ((Lap.square hn).smul _) |>.sub (H.lap_residual hn)).reval
    specialize he (n+1) (by exact_mod_cast (by omega : 3 ≤ n+1))
    push_cast at he
    rw [he]; ring
  rw [eq, poleKernel]
  cash only [hC x hx, hD x hx]

end OAI.NumberTheory.BSD.C16.Analytic
