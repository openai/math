module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Shots

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Optimizing shots: criterion

SR §§51–52.

Unlike the manuscript, we optimize across state **and** both
translation and time, and allow an ε-slope defect. The trial
settings are
* x (ground state)
* L ≥ 0 (translation)
* u ≥ 0 (negative log of proximal time).

Instead of tracking pressure parameters + temperature constants +
a heat derivative of an auxiliary term separately we work with

* π, the credit rate (targeting claim ρ),
* marginal, the derivative **of the correction in our objective**
  in L. In the limit this is the trace i.

The manuscript effective claim is `r₀ - K² - 2ζ`, the energy
bound `(2i - effective_claim)/4`, and the trace is
`r₀ - ζ - a∞` (= limit of heat derivative of the correction
along the test curve used in §52, up to o(1)).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Spectrum ι}

namespace Ports.Pressure
variable {G : Ground} {p : Ports ι G} {C π : ℝ}

/-- Objective. -/
def total (P : p.Pressure C π) (B u L : ℝ) (x : G.X) : ℝ :=
  p.mean B (Real.exp (-u)) L x + P.corr x L

def Maxes (P : p.Pressure C π) (ε B u L : ℝ) (x : G.X) : Prop :=
  ∀ (v M : ℝ), 0 ≤ v → 0 ≤ M → ∀ y,
    P.total B v M y ≤
      P.total B u L x + ε * (dist y x + |M-L| + |v-u|)

end Ports.Pressure

/-- Shot with pressure optimizer certificate. -/
structure Champ (R : Spectrum ι) (K C : ℝ) where
  z : Shot R K
  proj : z.p.Projection
  π : ℝ
  P : z.p.Pressure C π
  ε : ℝ
  nn : 0 ≤ ε
  u : ℝ
  interior : 1 ≤ u
  warm : 0 < z.L
  time : z.t = Real.exp (-u)
  opt : P.Maxes ε z.B u z.L z.x
  marginal : ℝ
  slope : HasDerivAt (P.corr z.x) marginal z.L

variable {K C : ℝ}

/-- Optimizing sequence. -/
structure Winning (ρ i : ℝ) (x : ℕ → Champ R K C) : Prop where
  pos : 0 < K
  nonneg : 0 ≤ C
  width : Tendsto (fun n => (x n).z.B) atTop atTop
  time : Tendsto (fun n => (x n).z.τ) atTop (𝓝 0)
  defect : Tendsto (fun n => (x n).ε) atTop (𝓝 0)
  claim : Tendsto (fun n => (x n).π) atTop (𝓝 ρ)
  slope : Tendsto (fun n => (x n).marginal) atTop (𝓝 i)

namespace Champ
variable (c : Champ R K C)

/-- Normalized-size control in our optimizer existence statement:
each term is small compared with u = -log time.

In particular the translation grows slower than in the manuscript;
there the base state is also parametrized differently.
-/
def relative :=
  (|c.P.total c.z.B c.u c.z.L c.z.x| + c.z.L + dist c.z.x c.z.G.o) / c.u

end Champ
end OAI.NumberTheory.Langlands.BlochKato.SR

end
end

/-!
# Optimizing implies admissible

Trace, energy and doubling estimates, SR §52.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {R : Spectrum ι} {K C : ℝ}

namespace Champ
variable (c : Champ R K C)

/-- One-shot energy estimate. -/
public lemma energy (hc : 0 ≤ C) :
    c.z.energy ≤ budget c.π c.z.trace + c.ε * (C + c.ε + 1/2) := by
  have h := c.z.p.energy_bound c.proj c.z.one_le c.z.ht hc c.P
    c.warm.le c.nn c.z.x ?_
  · rw [budget, Shot.energy, Shot.trace]
    linear_combination h
  · intro y d hd
    have o := c.opt _ _ (le_trans zero_le_one c.interior) (add_nonneg c.warm.le hd) y
    simpa only [Ports.Pressure.total, ← c.time, add_sub_cancel_left, abs_of_nonneg hd,
      sub_self, abs_zero, add_zero] using o

public lemma doubling : c.z.doubling ≤ c.ε := by
  have h : 2 * c.z.t ≤ Real.exp (-(c.u - 1)) := by
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, ← c.time]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [Real.add_one_le_exp 1]) c.z.ht.le
  have g := c.opt _ _ (sub_nonneg.mpr c.interior) c.warm.le c.z.x
  rw [Ports.Pressure.total, Ports.Pressure.total, ← c.time, dist_self, sub_self, abs_zero,
    sub_right_comm, sub_self, zero_sub, abs_neg, abs_one] at g
  rw [Shot.doubling]
  linear_combination c.z.p.mean_mono c.z.one_le (mul_pos two_pos c.z.ht) h c.z.L c.z.x + g

lemma heat (k : ℝ) : c.marginal * k - c.z.trace * k ≤ c.ε * |k| := by
  obtain ⟨f,hf,hfee,move⟩ := c.z.p.moving_fee c.z.one_le c.z.ht c.z.L
  let q d := c.z.L + k * d
  have hq : HasDerivAt q k 0 := by
    simpa only [mul_one] using! ((hasDerivAt_id' (0:ℝ)).const_mul k).const_add c.z.L
  have hq0 : q 0 = c.z.L := by simp [q]
  have h : HasDerivAt (fun d => c.P.corr c.z.x (q d)) (c.marginal * k) 0 :=
    HasDerivAt.comp _ (by rw [hq0]; exact c.slope) hq
  have e : Tendsto (fun d => 2 * f (c.z.x,2*k*d)) (𝓝[>] 0) (𝓝 c.z.trace) := by
    have cont : Continuous (fun d => 2 * f (c.z.x,2*k*d)) :=
      (hf.comp (by fun_prop)).const_mul _
    simpa only [mul_zero,hfee] using! (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (h.tendsto_slope_zero_right.sub (e.mul_const k)) ?_
  filter_upwards [self_mem_nhdsWithin, hq.continuousAt.continuousWithinAt.eventually
    (le_mem_nhds (by rw [hq0]; exact c.warm))] with d hd hqd
  change 0 < d at hd
  have g := move c.z.x (2*k*d)
  rw [show c.z.L + 2*k*d/2 = q d by unfold q; ring] at g
  have o := c.opt _ _ (le_trans zero_le_one c.interior) hqd c.z.x
  rw [Ports.Pressure.total, Ports.Pressure.total, ← c.time, dist_self,
    show q d - c.z.L = k*d from add_sub_cancel_left .., abs_mul, abs_of_pos hd,
    sub_self, abs_zero] at o
  rw [zero_add, hq0, smul_eq_mul, ← div_eq_inv_mul, sub_le_iff_le_add, div_le_iff₀ hd]
  linear_combination o + g

public lemma slope_estimate : |c.marginal - c.z.trace| ≤ c.ε := by
  have h := c.heat (-1)
  rw [abs_neg,abs_one] at h
  exact abs_le.mpr ⟨by linarith, by simpa using c.heat 1⟩

end Champ

/-- Every optimizing sequence satisfies the admissibility criterion
(in particular, the trace and integrated energy conclusions). -/
public theorem Winning.admiss {ρ i : ℝ} {x : ℕ → Champ R K C} (h : Winning ρ i x) :
    Admiss ρ i atTop (fun n => (x n).z) := by
  have ht : Tendsto (fun n => (x n).z.trace) atTop (𝓝 i) := by
    refine h.slope.congr_dist ?_
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [Real.dist_eq]; exact (x n).slope_estimate) h.defect
  refine ⟨h.width, h.time,
    squeeze_zero (fun n => (x n).z.doubling_nn) (fun n => (x n).doubling) h.defect, ht, ?_⟩
  have en : Tendsto (fun n => budget (x n).π (x n).z.trace +
      (x n).ε * (C + (x n).ε + 1/2)) atTop (𝓝 (budget ρ i)) := by
    simpa only [zero_mul, add_zero, budget] using
      (((ht.const_mul 2).sub h.claim).div_const 4).add
        (h.defect.mul ((h.defect.const_add C).add_const (1/2)))
  intro a ha
  filter_upwards [en.eventually (ge_mem_nhds ha)] with n hn
  exact ((x n).energy h.nonneg).trans hn

end OAI.NumberTheory.Langlands.BlochKato.SR
