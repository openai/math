module

public import OAI.NumberTheory.BSD.Prob.Law.Defs
import OAI.NumberTheory.BSD.Prob.Law.Basic
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
namespace OAI.NumberTheory.BSD.C03.ExtD.Reverse

open Filter
open scoped Topology

@[expose] public section

structure Layers where
  first : Law
  middle : Law
  last : Law

namespace Layers
variable (x y : Layers)

/-- Score the three layers. -/
def mix (m : ℝ) : Law :=
  x.first.shift m + x.middle + x.last.shift (-2*m)

/-- The three unshifted terms with positive drift in the convolution. -/
def corner :=
  x.first * y.first + (x.first * y.middle + x.middle * y.first)

/-- Total drift of this part. -/
def rate :=
  x.first.mass * (y.first.mass + y.middle.mass) +
    (x.first.mass + x.middle.mass) * y.first.mass

end Layers
end

namespace Layers
variable (x y : Layers)

/-- Expand the product, grouped by drift: 2,1,0,−1,−2,−4. -/
private theorem expand (m : ℝ) :
    x.mix m * y.mix m =
    (x.first * y.first).shift (2*m) +
    (x.first * y.middle + x.middle * y.first).shift (1*m) +
    x.middle * y.middle +
    (x.first * y.last + x.last * y.first).shift (-1*m) +
    (x.middle * y.last + x.last * y.middle).shift (-2*m) +
    (x.last * y.last).shift (-4*m) := by
  unfold mix Law.shift
  rw [one_mul, two_mul m, show -1*m = m + -2*m by ring,
      show -4*m = -2*m + -2*m by ring]
  simp only [Law.dirac_add]
  ring

private theorem up (P : Law) (t k : ℝ) (hk : 0 < k) :
    Tendsto (fun m => (P.shift (k*m)).call t - m*(k * P.mass))
      atTop (𝓝 (P.mean - t * P.mass)) := by
  have drift : Tendsto (fun m => t - k*m) atTop atBot := by
    refine tendsto_atBot.mpr fun b => (eventually_ge_atTop ((t-b)/k)).mono ?_
    intro m hm
    cash
  have h := (P.put_tendsto.comp drift).add_const (P.mean - t * P.mass)
  rw [zero_add] at h
  refine h.congr' (.of_forall fun m => ?_)
  beta_reduce
  rw [Function.comp_apply, Law.call_shift, Law.put_eq]
  ring

private theorem down (P : Law) (t k : ℝ) (hk : k < 0) :
    Tendsto (fun m => (P.shift (k*m)).call t) atTop (𝓝 0) := by
  have drift : Tendsto (fun m => t - k*m) atTop atTop := by
    refine tendsto_atTop.mpr fun b => (eventually_ge_atTop ((b-t)/(-k))).mono ?_
    intro m hm
    cash
  simp_rw [Law.call_shift]
  exact P.call_tendsto.comp drift

/-- Asymptotic convolution call value after removing the linear term. -/
public theorem asymptotic (t : ℝ) :
    Tendsto (fun m => (x.mix m * y.mix m).call t - m * x.rate y)
      atTop (𝓝 ((x.corner y).mean - t * (x.corner y).mass +
        (x.middle * y.middle).call t)) := by
  have h₂ := up (x.first * y.first) t 2 (by norm_num)
  have h₁ := up (x.first * y.middle + x.middle * y.first) t 1 (by norm_num)
  have d₁ := down (x.first * y.last + x.last * y.first) t (-1) (by norm_num)
  have d₂ := down (x.middle * y.last + x.last * y.middle) t (-2) (by norm_num)
  have d₄ := down (x.last * y.last) t (-4) (by norm_num)
  have h := ((((h₂.add h₁).add_const ((x.middle * y.middle).call t)).add d₁).add d₂).add d₄
  simp only [add_zero] at h
  rw [corner, Law.mean_add, Law.mass_add, mul_add, add_sub_add_comm]
  refine h.congr' (.of_forall fun m => ?_)
  beta_reduce
  rw [expand, Law.call_add, Law.call_add, Law.call_add, Law.call_add, Law.call_add]
  simp only [rate, Law.mass_add, Law.mass_mul]
  ring

public theorem bound (t z : ℝ)
    (h : ∀ m : ℝ, 0 ≤ m → z + m * x.rate y ≤ (x.mix m * y.mix m).call t) :
    z ≤ (x.corner y).mean - t * (x.corner y).mass + (x.middle * y.middle).call t :=
  ge_of_tendsto (x.asymptotic y t) <| (eventually_ge_atTop 0).mono fun m hm =>
    le_sub_iff_add_le.mpr (h m hm)

end Layers
end OAI.NumberTheory.BSD.C03.ExtD.Reverse
