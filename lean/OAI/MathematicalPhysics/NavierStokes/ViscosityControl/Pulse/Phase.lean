module

public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse.Gauge
import Mathlib.Analysis.PSeries

/-!
# A phase-adapted Sobolev gauge

V §3 uses the lift of the equation to space × phase circle, separating
the phase mean from all other harmonics to control high Sobolev norms.
Here we work directly on ℝ³ and use as weight the **minimum** of the
product-space weights over all preimages of the frequency:

`G(ξ) = min_j (⟨ξ - j k⟩ + |j|)^m`.

Here `k` is the carrier frequency; `⟨ξ⟩` (`br ξ`) is the ordinary
order-one Sobolev weight (thus uses angular frequency). Up to half the
carrier frequency, `G` agrees with the ordinary Sobolev weight and
we can compute low frequencies as with the phase mean.

Here we develop these gauges and formulate `Packet`, hypotheses for
leaving a desired increment from a decaying wave. Also the concrete
seed (`wave`) and response formulas of V §3.
-/

open OAI.Analysis.VectorCalculus (R3)
open OAI.Analysis
open Fourier.WeightedSobolev
open scoped NormEstimates VectorCalculus

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse
open Filter Set
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob
open scoped Real RealInnerProductSpace
open _root_.MeasureTheory
open Analysis.Fourier.WeightedSobolev.HartleySpace

/-- Transverse unit directions: propagation `n` and polarization `e`. -/
structure Frame where
  n : R3
  e : R3
  norm_n : ‖n‖ = 1
  norm_e : ‖e‖ = 1
  perp : ⟪e, n⟫ = 0

def Frame.k (p : Frame) (N : ℝ) := (N / (2 * π)) • p.n

structure Phase where
  frame : Frame
  N : ℝ
  one : 1 ≤ N

namespace Phase

variable (p : Phase)

def k := p.frame.k p.N
def eps := p.N⁻¹

theorem pos : 0 < p.N := zero_lt_one.trans_le p.one
theorem ep : 0 < p.eps := inv_pos.mpr p.pos
theorem eN : p.eps * p.N = 1 := inv_mul_cancel₀ p.pos.ne'
theorem e1 : p.eps ≤ 1 := inv_le_one_of_one_le₀ p.one

theorem rad_k : angularFrequency p.k = p.N := by
  have hp : 0 < 2 * π := by positivity
  rw [k, Frame.k, angularFrequency, norm_smul, Real.norm_of_nonneg (div_nonneg p.pos.le hp.le),
    p.frame.norm_n, mul_one, mul_div_cancel₀ _ hp.ne']

theorem rad_shear (j : ℤ) : angularFrequency ((j : ℝ) • p.k) = |(j : ℝ)| * p.N := by
  rw [← p.rad_k, angularFrequency, norm_smul, Real.norm_eq_abs, mul_left_comm]
  rfl

def branch (j : ℤ) (ξ : R3) := br (ξ - (j : ℝ) • p.k) + |(j : ℝ)|
def cost (ξ : R3) := ⨅ j : ℤ, p.branch j ξ

theorem one_branch (j : ℤ) (ξ : R3) : 1 ≤ p.branch j ξ :=
  (one_br _).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem cost_le (ξ : R3) (j : ℤ) : p.cost ξ ≤ p.branch j ξ :=
  ciInf_le ⟨1, by rintro _ ⟨i, rfl⟩; exact p.one_branch i ξ⟩ j

theorem cost_eq (ξ : R3) : ∃ j, p.cost ξ = p.branch j ξ := by
  have h : Tendsto (fun j => p.branch j ξ) cofinite atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (br_pos _).le)
      (tendsto_norm_cocompact_atTop.comp Int.tendsto_coe_cofinite)
  obtain ⟨j, hj⟩ := h.exists_forall_le
  exact ⟨j, le_antisymm (p.cost_le ξ j) (le_ciInf hj)⟩

theorem cost_pos (ξ : R3) : 0 < p.cost ξ :=
  zero_lt_one.trans_le (le_ciInf fun j => p.one_branch j ξ)

theorem cost_br (ξ : R3) : p.cost ξ ≤ br ξ := by
  simpa [branch] using p.cost_le ξ 0

theorem cost_neg (ξ : R3) : p.cost (-ξ) = p.cost ξ := by
  have h (ξ : R3) : p.cost (-ξ) ≤ p.cost ξ := by
    obtain ⟨j, hj⟩ := p.cost_eq ξ
    simpa only [hj, branch, Int.cast_neg, neg_smul, abs_neg, neg_sub_neg, ← neg_sub ξ,
      br_neg] using p.cost_le (-ξ) (-j)
  exact le_antisymm (h ξ) (by simpa only [neg_neg] using h (-ξ))

theorem cost_add (ξ η : R3) : p.cost (ξ + η) ≤ p.cost ξ + p.cost η := by
  obtain ⟨i, hi⟩ := p.cost_eq ξ
  obtain ⟨j, hj⟩ := p.cost_eq η
  refine (p.cost_le _ (i + j)).trans ?_
  rw [hi, hj]
  unfold branch
  rw [Int.cast_add, add_smul, add_sub_add_comm, add_add_add_comm (br (ξ - _))]
  exact add_le_add (br_add ..) (abs_add_le ..)

def G (m : ℕ) : Gauge m where
  w ξ := p.cost ξ ^ m
  meas := by
    refine (Measurable.iInf (f := p.branch) (fun j => Continuous.measurable ?_)).pow_const _
    unfold branch
    fun_prop
  nonneg ξ := pow_nonneg (p.cost_pos ξ).le _
  neg ξ := by rw [cost_neg]
  bound := by
    refine ⟨1, fun ξ => ?_⟩
    rw [one_mul, poly]
    exact pow_le_pow_left₀ (p.cost_pos ξ).le (p.cost_br ξ) _

theorem tame (m : ℕ) : (p.G m).Tame := fun ξ η =>
  tame_pow (p.cost_pos ξ) (p.cost_pos η) (p.cost_pos _) (p.cost_add ξ η)

theorem G_le (m : ℕ) (ξ : R3) : (p.G m).w ξ ≤ (H m).w ξ := by
  rw [H_w]
  exact pow_le_pow_left₀ (p.cost_pos ξ).le (p.cost_br ξ) _

theorem H_le (m : ℕ) (ξ : R3) : (H m).w ξ ≤ p.N ^ m * (p.G m).w ξ := by
  rw [H_w, G]
  change _ ≤ _ * p.cost ξ ^ m
  rw [← mul_pow]
  refine pow_le_pow_left₀ (br_pos ξ).le ?_ _
  obtain ⟨j, hj⟩ := p.cost_eq ξ
  rw [hj, branch, mul_add, mul_comm p.N |(j : ℝ)|]
  have h := br_add_rad (ξ - (j : ℝ) • p.k) ((j : ℝ) • p.k)
  rw [sub_add_cancel, p.rad_shear] at h
  exact h.trans (add_le_add_left (le_mul_of_one_le_left (br_pos _).le p.one) _)

theorem split (ξ : R3) {j : ℤ} (hj : j ≠ 0) :
    p.N ≤ angularFrequency ξ + angularFrequency (ξ - (j : ℝ) • p.k) := by
  have hj' : 1 ≤ |(j : ℝ)| := by exact_mod_cast Int.add_one_le_iff.mpr (abs_pos.mpr hj)
  have h := angularFrequency_add ξ (-(ξ - (j : ℝ) • p.k))
  rw [← sub_eq_add_neg, sub_sub_cancel, angularFrequency_neg, p.rad_shear] at h
  exact (le_mul_of_one_le_left p.pos.le hj').trans h

theorem low (m : ℕ) {ξ : R3} (h : 2 * p.eps * angularFrequency ξ ≤ 1) : (p.G m).w ξ = (H m).w ξ := by
  rw [H_w]
  have hr : angularFrequency ξ + angularFrequency ξ ≤ p.N := by
    rw [← two_mul, ← inv_mul_le_one₀ p.pos, mul_left_comm, ← mul_assoc]
    exact h
  suffices p.cost ξ = br ξ from congrArg (· ^ m) this
  refine le_antisymm (p.cost_br ξ) (le_ciInf fun j => ?_)
  by_cases hj : j = 0
  · simp [hj, branch]
  have hr' := le_of_add_le_add_left (hr.trans (p.split ξ hj))
  refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg _))
  unfold br
  have := angularFrequency_nn ξ
  gcongr

theorem shifted (m : ℕ) (ξ : R3) {j : ℤ} (hj : |(j : ℝ)| ≤ 2) :
    (p.G m).w ξ ≤ 3 ^ m * br (ξ - (j : ℝ) • p.k) ^ m := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (p.cost_pos ξ).le ((p.cost_le ξ j).trans ?_) _
  unfold branch
  linear_combination 2 * one_br (ξ - (j : ℝ) • p.k) + hj

variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem G_H (v : Sobolev m E) : ‖(p.G m).lift v‖ ≤ ‖v‖ :=
  ((p.G m).mono (H m) (p.G_le m) v).trans_eq (Gauge.norm_H v)

theorem H_G (v : Sobolev m E) : ‖v‖ ≤ p.N ^ m * ‖(p.G m).lift v‖ :=
  (Gauge.norm_H v).symm.trans_le ((H m).le (p.G m) (p.H_le m) v)

/-- Gap at high frequencies; exact phase cost at low frequencies. -/
theorem gap (v : Sobolev m E) :
    ‖v‖ ^ 2 ≤ 2 ^ 2 * ‖((H m).diss p.eps).lift v‖ ^ 2 + ‖(p.G m).lift v‖ ^ 2 := by
  rw [← Gauge.norm_H v, ← one_mul (‖(p.G m).lift v‖ ^ 2)]
  refine Gauge.sq_le _ _ _ (fun ξ => ?_) v rfl
  rw [one_mul]
  rcases le_total (2 * p.eps * angularFrequency ξ) 1 with h | h
  · rw [p.low m h]
    exact le_add_of_nonneg_left (by positivity)
  · refine le_trans ?_ (le_add_of_nonneg_right (sq_nonneg _))
    rw [← mul_pow, Gauge.diss_w _ p.ep.le, ← mul_assoc]
    refine pow_le_pow_left₀ ((H m).nonneg _) (le_mul_of_one_le_left ((H m).nonneg _) ?_) _
    rw [mul_min_of_nonneg _ _ zero_le_two, ← mul_assoc]
    exact le_min (by norm_num) h

theorem recover (v : Sobolev (m + 2) E) :
    ‖toWeight (.polynomial m) v‖ ≤ 2 * p.eps * ‖v‖ + ‖(p.G (m + 2)).soft.lift v‖ := by
  have he := p.ep
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [add_sq, mul_pow]
  refine le_trans ?_ (add_le_add_left (le_add_of_nonneg_right (by positivity)) _)
  rw [← Gauge.norm_H, ← Gauge.norm_H v]
  have hv : Weight.polynomial m ≤ Weight.polynomial (m + 2) := Weight.le_up _ _
  rw [← one_mul (‖(p.G (m + 2)).soft.lift v‖ ^ 2)]
  refine Gauge.sq_le _ _ _ (fun ξ => ?_) v (hartleyTransform_toWeight hv _)
  have hb := br_pos ξ
  rw [one_mul, ← mul_pow, H_w, H_w]
  rcases le_total (2 * p.eps * angularFrequency ξ) 1 with h | h
  · rw [Gauge.soft_w, p.low _ h, H_w, pow_add, mul_div_cancel_right₀ _ (by positivity)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) (le_add_of_nonneg_right (sq_nonneg _))
    rw [pow_add, mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) (h.trans (mul_le_mul_of_nonneg_left
      ((rad_br ξ).trans (le_self_pow₀ (one_br _) (by decide))) (by positivity)))

/-! ## Algebra estimate in the phase norm -/

private theorem majorant {f : R3 → ℝ} (g : ℤ → R3 → ℝ)
    (hf : Measurable f) (hf0 : 0 ≤ᵐ[volume] f) (hg : ∀ j, Integrable (g j))
    (hg0 : ∀ j ξ, 0 ≤ g j ξ) {b : ℤ → ℝ} (hs : Summable b)
    (he : ∀ j, ∫ ξ, g j ξ = b j) (h : ∀ ξ, ∃ j, f ξ ≤ g j ξ) :
    Integrable f ∧ ∫ ξ, f ξ ≤ ∑' j, b j := by
  have hb j : 0 ≤ b j := (integral_nonneg (hg0 j)).trans_eq (he j)
  have hl : ∫⁻ ξ, ENNReal.ofReal (f ξ) ≤ ENNReal.ofReal (∑' j, b j) := calc
    _ ≤ ∫⁻ ξ, ∑' j, ENNReal.ofReal (g j ξ) := by
      refine lintegral_mono fun ξ => ?_
      obtain ⟨j, hj⟩ := h ξ
      exact (ENNReal.ofReal_le_ofReal hj).trans (ENNReal.le_tsum (f := fun k => ENNReal.ofReal (g k ξ)) j)
    _ = _ := by
      rw [lintegral_tsum (fun j => (hg j).aemeasurable.ennreal_ofReal),
        ENNReal.ofReal_tsum_of_nonneg hb hs]
      refine tsum_congr fun j => ?_
      rw [← he j, ofReal_integral_eq_lintegral_ofReal (hg j) (.of_forall (hg0 j))]
  have hi : Integrable f :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hf0).mpr
      (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hf0,
    ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hb)] at hl
  exact ⟨hi, hl⟩

/-- Uniform Wiener bound, by summing over all phase preimages. -/
theorem uniform_wiener (hm : 3 ≤ m) :
    ∃ K ≥ 0, ∀ p : Phase, Wiener (p.G m) K := by
  let a (j : ℤ) := (|(j : ℝ)| + 1)⁻¹ ^ 2
  let w (ξ : R3) := (br ξ ^ 2)⁻¹ ^ 2
  have hs : Summable a := by
    rw [summable_int_iff_summable_nat_and_neg]
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
    simpa [a, inv_pow] using h
  have hw : Integrable w := by simpa only [w, ← poly] using mem_inv_polynomial.integrable_sq
  refine ⟨Real.sqrt (∑' j, a j * ∫ ξ, w ξ), Real.sqrt_nonneg _, fun p => ?_⟩
  have hi : Integrable (fun ξ => ((p.G m).w ξ)⁻¹ ^ 2) ∧
      ∫ ξ, ((p.G m).w ξ)⁻¹ ^ 2 ≤ ∑' j, a j * ∫ ξ, w ξ := by
    refine majorant (fun j ξ => a j * w (ξ - (j : ℝ) • p.k))
      ((p.G m).meas.inv.pow_const _) (.of_forall fun ξ => sq_nonneg _)
      (fun _ => (hw.comp_sub_right _).const_mul _)
      (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (hs.mul_right _) (fun _ => by rw [integral_const_mul, integral_sub_right_eq_self]) ?_
    intro ξ
    obtain ⟨j, hj⟩ := p.cost_eq ξ
    let η := ξ - (j : ℝ) • p.k
    use j
    change (p.cost ξ ^ m)⁻¹ ^ 2 ≤ a j * w η
    have := br_pos η
    unfold a w
    rw [hj, ← mul_pow, ← mul_inv]
    have hb := p.one_branch j ξ
    refine pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity)
      (le_trans ?_ (pow_le_pow_right₀ hb hm))) _
    rw [pow_succ' _ 2]
    have h₁ : br η ≤ p.branch j ξ := le_add_of_nonneg_right (abs_nonneg _)
    have h₂ : |(j : ℝ)| + 1 ≤ p.branch j ξ := by
      rw [add_comm]; exact add_le_add_left (one_br η) _
    gcongr
  have h := (memLp_two_iff_integrable_sq (p.G m).meas.inv.aestronglyMeasurable).mpr hi.1
  exact ⟨.of_forall (fun ξ => pow_pos (p.cost_pos ξ) _),
    h, (sqrt_int h).trans_le (Real.sqrt_le_sqrt hi.2)⟩

theorem G_one (ξ : R3) : 1 ≤ (p.G m).w ξ :=
  one_le_pow₀ (le_ciInf fun j => p.one_branch j ξ)

end Phase

variable {m : ℕ}

def flux (c : ℝ) (v : Sobolev m R3) := c • HartleySpace.outer v v

namespace Phase

/-- The two product estimates on the flux that we use. -/
structure AlgebraBound (m : ℕ) (p : Phase) (c B : ℝ) : Prop where
  tame (v : Sobolev m R3) : ‖flux c v‖ ≤ B * ‖(p.G m).lift v‖ * ‖v‖
  sub (v w : Sobolev m R3) : ‖(p.G m).lift (flux c v - flux c w)‖ ≤
    B * ‖(p.G m).lift (v - w)‖ * (‖(p.G m).lift v‖ + ‖(p.G m).lift w‖)

theorem algebra (hm : 3 ≤ m) (M : ℝ) :
    ∀ᶠ B in atTop, ∀ (p : Phase) {c : ℝ}, |c| ≤ M → AlgebraBound m p c B := by
  obtain ⟨K, hk, hw⟩ := uniform_wiener hm
  have hm' : 2 ≤ m := by omega
  filter_upwards [eventually_ge_atTop (M * (2 ^ (m + 2) * K))] with B hb p c hc
  have h : |c| * (2 ^ (m + 2) * K) ≤ B :=
    (mul_le_mul_of_nonneg_right hc (by positivity)).trans hb
  let g := fun v : Sobolev m R3 => ‖(p.G m).lift v‖
  have g₀ v : 0 ≤ g v := norm_nonneg _
  constructor
  · intro v
    calc
      ‖flux c v‖ = |c| * _ := norm_smul ..
      _ ≤ |c| * (2 ^ (m + 2) * ‖v‖ * (K * g v)) :=
        mul_le_mul_of_nonneg_left ((H_outer hm' v).trans
          (mul_le_mul_of_nonneg_left ((hw p).le v) (by positivity))) (abs_nonneg _)
      _ = |c| * (2 ^ (m + 2) * K) * g v * ‖v‖ := by ring
      _ ≤ B * g v * ‖v‖ := by have := g₀ v; gcongr
  · have step (u v : Sobolev m R3) :
        ‖(p.G m).lift (c • HartleySpace.outer u v)‖ ≤ B * g u * g v := by
      rw [map_smul, norm_smul]
      have hu := g₀ u
      have hv := g₀ v
      calc
        _ ≤ |c| * (2 ^ (m + 1) * (g u * (K * g v) + (K * g u) * g v)) := by
          refine mul_le_mul_of_nonneg_left
            (((p.G m).outer_le hm' (p.tame m) u v).trans ?_) (abs_nonneg _)
          unfold g
          gcongr <;> apply (hw p).le
        _ = |c| * (2 ^ (m + 2) * K) * g u * g v := by ring
        _ ≤ _ := by gcongr
    intro v w
    have he : flux c v - flux c w =
        c • HartleySpace.outer (v - w) v + c • HartleySpace.outer w (v - w) := by
      rw [map_sub, _root_.sub_apply, map_sub, ← smul_add, sub_add_sub_cancel,
        smul_sub, flux, flux]
    rw [he, map_add]
    exact (norm_add_le ..).trans
      ((add_le_add (step ..) (step ..)).trans_eq (by unfold g; ring))

end Phase

/-!
## Pulse approximation

Spectral hypotheses `Packet` on the oscillatory seed, an approximate
solution, and the error equation in the short wave expansion (V §3).
-/

/-- Hypotheses to leave target increment `T` by seed `S`. The rescaled seed
is close to `L`, an approximate Laplacian eigenfunction with controlled
defect `F = (1 + ε² Δ)L`. The flux gives total increment
`J = D flux(L)/2`, whose difference from `T` is small when
measured two orders lower in the phase gauge. -/
structure Packet (p : Phase) (c B : ℝ) (S T : Sobolev m R3) where
  L : Sobolev m R3
  F : Sobolev m R3
  J : Sobolev m R3
  seed : ‖(p.G m).lift (p.eps • S - L)‖ ≤ B * p.eps
  main : ‖(p.G m).lift L‖ ≤ B
  heat : ‖(p.G m).lift F‖ ≤ B * p.eps
  fast : ‖(p.G m).lift J‖ ≤ B
  target : ‖T‖ ≤ B
  heat_eq : F.HasHartleyTransform (fun ξ => (1 - (p.eps * angularFrequency ξ) ^ 2) • L.hartleyTransform ξ)
  low_seed : ‖(p.G m).soft.lift S‖ ≤ B * p.eps
  low_J : ‖(p.G m).soft.lift (J - T)‖ ≤ B * p.eps
  J_eq : ((2 : ℝ) • J).HasHartleyTransform (fun ξ => Dsym ξ ((flux c L).hartleyTransform (-ξ)))

def s (r : ℝ) := Real.exp (-r)

@[fun_prop] theorem continuous_s : Continuous s := by unfold s; fun_prop
theorem s_pos (r : ℝ) : 0 < s r := Real.exp_pos _
theorem s_le {r : ℝ} (hr : 0 ≤ r) : s r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
theorem ds (r : ℝ) : HasDerivAt s (-s r) r := by
  unfold s
  simpa using (hasDerivAt_neg r).exp

namespace Packet

variable {p : Phase}

local notation "ε" => p.eps
variable {c B : ℝ} {S T : Sobolev m R3} (w : Packet p c B S T)

def W (r : ℝ) := s r • w.L

/-- Residual left by the decaying wave. -/
def f (r : ℝ) := s r • w.F + ε • s r ^ 2 • ((2 : ℝ) • w.J)

variable {V : ℝ → Sobolev m R3} {r : ℝ}

def tail (u : Sobolev m R3) (r : ℝ) := flux c u - flux c (w.W r)

/-- Subtract off the self-interaction of the leading term. -/
theorem evolves (h : Evolves ε V r (flux c (V r)) 0) :
    Evolves ε V r (w.tail (V r) r) (ε • s r ^ 2 • ((2 : ℝ) • w.J)) := by
  obtain ⟨d, hd, he⟩ := h
  rw [add_zero] at hd
  have hw : flux c (w.W r) = s r ^ 2 • flux c w.L := by
    rw [W, flux, map_smul, map_smul, _root_.smul_apply, smul_smul (s r), ← sq, smul_comm]
    rfl
  rw [tail, hw]
  refine ⟨d - _, by rw [sub_add_cancel]; exact hd, ?_⟩
  refine (he.sub ((w.J_eq.smul _).smul ε)).congr_ae ?_
  filter_upwards [((flux c (V r)).hasHart.sub
    ((flux c w.L).hasHart.smul (s r ^ 2))).ae_neg] with ξ e
  rw [e, map_sub, map_smul]
  module

theorem error (h : Evolves ε V r (flux c (V r)) 0) :
    Evolves ε (V - w.W) r (w.tail (V r) r) (w.f r) := by
  obtain ⟨d, hd, he⟩ := w.evolves h
  refine ⟨d + s r • (w.L - w.F), (hd.sub ((ds r).smul_const w.L)).congr_deriv ?_, ?_⟩
  · rw [f]; module
  have hL := w.L.hasHart
  refine (he.add ((hL.sub w.heat_eq).smul _)).congr_ae ?_
  filter_upwards [((V r).hasHart.sub (hL.smul (s r))).ae] with ξ e
  rw [Pi.sub_apply, W, e]; module

local notation "G" => Gauge.lift (p.G m)

theorem W_le (r : ℝ) : ‖G (w.W r)‖ ≤ B * s r := by
  rw [W, map_smul, norm_smul, Real.norm_of_nonneg (s_pos r).le, mul_comm B]
  exact mul_le_mul_of_nonneg_left w.main (s_pos r).le

theorem f_le {r : ℝ} (hr : 0 ≤ r) : ‖G (w.f r)‖ ≤ (3 * B * ε) * s r := by
  have hs := s_pos r
  rw [f, map_add, map_smul, map_smul, map_smul, map_smul]
  calc
    _ ≤ _ := norm_add_le ..
    _ ≤ s r * (B * ε) + ε * (s r * (2 * B)) := by
      rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hs.le,
        Real.norm_of_nonneg p.ep.le, Real.norm_of_nonneg (sq_nonneg _), norm_smul,
        Real.norm_of_nonneg zero_le_two]
      have he := p.ep
      gcongr
      · exact w.heat
      · exact pow_le_of_le_one hs.le (s_le hr) (by decide)
      · exact w.fast
    _ = _ := by ring

/-- Mean calculation. With two orders to spare we can directly
track the total increment. -/
def residual (V : ℝ → Sobolev m R3) (r : ℝ) :=
  p.N • (V r - V 0) - (1 - s r ^ 2) • w.J

theorem derivative (h : Evolves ε V r (flux c (V r)) 0) :
    ∃ d, HasDerivAt (w.residual V) d r ∧
      ‖(p.G m).soft.lift d‖ ≤ ε * ‖G (V r)‖ + ‖G (w.tail (V r) r)‖ := by
  obtain ⟨d, hd, he⟩ := two_lower (w.evolves h) p.ep.le (p.G m)
  refine ⟨p.N • d, ?_, ?_⟩
  · refine (((hd.sub_const (V 0)).const_smul p.N).sub
      ((((ds r).fun_pow 2).const_sub 1).smul_const w.J)).congr_deriv ?_
    rw [smul_add, smul_smul p.N, mul_comm p.N, p.eN]
    module
  rw [map_smul, norm_smul, Real.norm_of_nonneg p.pos.le]
  refine (mul_le_mul_of_nonneg_left he p.pos.le).trans ?_
  rw [sq, mul_assoc, ← mul_add, ← mul_assoc, mul_comm p.N, p.eN, one_mul]

end Packet

/-!
## Waves and response operators

Definition of the wave packet (V §3). See `wave_apply` for the curl formula.
-/

/-- Velocities for the pulse estimate. -/
abbrev Vel (m : ℕ) := Sobolev m R3

/-- Scalar amplitudes. Two extra orders for convenience. -/
abbrev Amp (m : ℕ) := Sobolev (m + 2) ℝ

theorem ord (m) : 2 ≤ (Weight.polynomial (m + 2)).order := by simp
theorem w0 (m) : Weight.polynomial m ≤ Weight.polynomial (m + 2) := Weight.le_up _ _
theorem w1 (m) : (Weight.polynomial m).up 1 ≤ Weight.polynomial (m + 2) :=
  Weight.le_up (.polynomial (m + 1)) 1

/-- Multiply amplitudes. -/
def times : Amp m →L[ℝ] Amp m →L[ℝ] Amp m :=
  HartleySpace.bilinear (ContinuousLinearMap.mul ℝ ℝ)

theorem times_apply (f g : Amp m) (x) : times f g x = f x * g x :=
  HartleySpace.bilinear_apply (ord m) (ContinuousLinearMap.mul ℝ ℝ) f g x

def line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ _).smulRight x

theorem line_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) (r : ℝ) :
    line x r = r • x := rfl

def tensor (e : R3) : Amp m →L[ℝ] Sobolev (m + 2) Tensor :=
  HartleySpace.map (line (VectorCalculus.outer e e))

theorem tensor_hart (e : R3) (d : Amp m) {φ} (h : d.HasHartleyTransform φ) :
    (tensor e d).HasHartleyTransform (fun ξ => φ ξ • VectorCalculus.outer e e) :=
  h.map (line (VectorCalculus.outer e e))

theorem tensor_apply (e : R3) (d : Amp m) (x) :
    tensor e d x = d x • VectorCalculus.outer e e :=
  HartleySpace.map_apply (ord m) (line (VectorCalculus.outer e e)) d x

/-- Stress to velocity, `-P div (d e ⊗ e)`. -/
def stress (e : R3) : Amp m →L[ℝ] Vel m :=
  -(leray ∘L HartleySpace.matrixDivergence (.polynomial m) ∘L tensor e)

theorem stress_eq (e : R3) (d : Amp m) :
    stress e d = -leray (HartleySpace.matrixDivergence (.polynomial m) (tensor e d)) := rfl

theorem stress_hart (e : R3) (d : Amp m) :
    (stress e d).HasHartleyTransform (fun ξ => Dsym ξ ((tensor e d).hartleyTransform (-ξ))) :=
  ((tensor e d).hasHart.matrixDivergence (w1 m)).leray.neg

def deposit (c : ℝ) (d : Amp m) := (c / 4) • times d d

/-- Limiting velocity increment from one wave. -/
def response (e : R3) (c : ℝ) (d : Amp m) := stress e (deposit c d)

/-! ## Wave seed -/

open Modulation

def modSin (a : R3) : Amp m →L[ℝ] Amp m :=
  (2 : ℝ)⁻¹ • (HartleySpace.reflect ∘L (T a - T (-a)))

theorem modSin_hart (a : R3) (d : Amp m) :
    (modSin a d).HasHartleyTransform (fun ξ => (2 : ℝ)⁻¹ • (d.hartleyTransform (-ξ + a) - d.hartleyTransform (-ξ + -a))) :=
  ((has_T a d).sub (has_T (-a) d)).reflect.smul _

theorem modSin_apply (a : R3) (d : Amp m) (x) :
    modSin a d x = d x * Real.sin (2 * π * ⟪a, x⟫) := by
  have e (a : R3) : (T a d : R3 → ℝ) = hartTranslate a d := by
    refine coe_eq ?_ (phys_T a d)
    have hd := d.continuous (ord m)
    unfold hartTranslate
    fun_prop
  change ((2 : ℝ)⁻¹ • HartleySpace.reflect (T a d - T (-a) d)) x = _
  rw [HartleySpace.smul_apply (ord m), reflect_apply (ord m), HartleySpace.sub_apply (ord m),
    e, e, hartTranslate, hartTranslate]
  simp only [inner_neg_left, inner_neg_right, mul_neg, neg_neg, Real.cos_neg, Real.sin_neg,
    real_inner_comm x a, smul_eq_mul]
  ring

variable (f : Frame) (N : ℝ)

def potential : Amp m →L[ℝ] Sobolev (m + 2) R3 :=
  HartleySpace.map (line (VectorCalculus.cross f.e f.n)) ∘L modSin (f.k N)

def wave : Amp m →L[ℝ] Vel m := HartleySpace.curl (.polynomial m) ∘L potential f N

theorem potential_apply (d : Amp m) (x) :
    potential f N d x = (d x * Real.sin (N * ⟪f.n, x⟫)) • VectorCalculus.cross f.e f.n := by
  rw [potential, ContinuousLinearMap.comp_apply, HartleySpace.map_apply (ord m), line_apply,
    modSin_apply, Frame.k, real_inner_smul_left, ← mul_assoc,
    mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]

theorem wave_apply (hm : 1 ≤ m) (d : Amp m) (x) :
    wave f N d x = VectorCalculus.curl
      (fun y => (d y * Real.sin (N * ⟪f.n, y⟫)) • VectorCalculus.cross f.e f.n) x := by
  rw [← funext (potential_apply f N d)]
  have h := (potential f N d).contDiff (k := 1) (by simp; omega)
  rw [Nat.cast_one] at h
  exact curl_apply (w1 m) h x

theorem wave_support (hm : 1 ≤ m) (d : Amp m) :
    tsupport (wave f N d) ⊆ tsupport d := by
  rw [funext (wave_apply f N hm d)]
  exact VectorCalculus.curl_op.tsupport_subset.trans (closure_mono (fun _ h hd =>
    h (by simp only [hd, zero_mul, zero_smul])))

theorem leray_wave (d : Amp m) :
    leray (wave f N d) = wave f N d :=
  leray_curl (w1 m) _

end OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse
