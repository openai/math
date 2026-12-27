module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Loud


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory Metric Real Asymptotics

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound P3.Potential Behavior

/-- Height parameter M (in the vertical estimate). -/
def tenor (y : ℝ) : ℝ := 1 + log (2 + |y|)

lemma one_le_tenor (y : ℝ) : 1 ≤ tenor y :=
  le_add_of_nonneg_right (log_nonneg (by linarith [abs_nonneg y]))

/-- Constants uniform also in height. -/
structure Timing where
  P : Growth
  C : ℝ → ℝ
  nonneg : ∀ T, 0 ≤ C T

/-- Sufficient radius, polynomial in T + log (1+M). -/
def Timing.start (d : Timing) (T y : ℝ) : ℝ :=
  d.P (T + ell (tenor y))

/-- Both estimates for one potential φ, with a chosen
positive/negative measure presentation μ of its curvature. -/
structure Measured (a : ℝ) (d : Timing) (T : ℝ) (φ : ℂ → ℝ) (μ : Mass) : Prop where
  geom : HasCurvature φ μ
  move (u : ℝ) (hu : T ≤ u) :
    (∫ z in closedBall (u : ℂ) (u/4), |φ z|) ≤ exp (-a*T)
  area (y r : ℝ) (hr : d.start T y ≤ r) :
    (∫ z in closedBall (Complex.I * y) r, |φ z|) ≤ d.C T * r^3 * (r + tenor y)
  mass (y r : ℝ) (hr : d.start T y ≤ r) :
    μ.total.real (closedBall (Complex.I * y) r) ≤ d.C T * r * (r + tenor y)

namespace Measured

variable {a T : ℝ} {d : Timing} {φ ψ : ℂ → ℝ} {μ : Mass}

lemma congr (h : Measured a d T φ μ) (he : φ =ᵐ[volume] ψ) : Measured a d T ψ μ where
  geom := h.geom.congr (aeOn_univ.mpr he)
  move u hu := le_trans (le_of_eq (integral_congr_ae (ae_restrict_of_ae
    (he.symm.mono fun _ e => congrArg abs e)))) (h.move u hu)
  area y r hr := le_trans (le_of_eq (integral_congr_ae (ae_restrict_of_ae
    (he.symm.mono fun _ e => congrArg abs e)))) (h.area y r hr)
  mass := h.mass

lemma quadratic (h : Measured a d T φ μ) : DiskQuadratic φ := by
  have := d.nonneg T
  have hh := (eventually_ge_atTop (d.start T 0)).and ((eventually_ge_atTop (tenor 0)).and
    (eventually_ge_atTop 0))
  constructor
  · rw [bigO_pow (fun _ => integral_nonneg fun _ => abs_nonneg _)]
    refine ⟨d.C T * 2, ?_⟩
    filter_upwards [hh] with r hr
    have ha := h.area 0 r hr.1
    rw [Complex.ofReal_zero, mul_zero] at ha
    have := hr.2.2
    calc
      _ ≤ d.C T * r^3 * (r + tenor 0) := ha
      _ ≤ d.C T * r^3 * (r + r) := by gcongr; exact hr.2.1
      _ = _ := by ring
  · refine ⟨d.C T * 2, ?_⟩
    filter_upwards [hh] with r hr
    refine ⟨μ, h.geom, ?_⟩
    have ha := h.mass 0 r hr.1
    rw [Complex.ofReal_zero, mul_zero] at ha
    have := hr.2.2
    calc
      _ ≤ d.C T * r * (r + tenor 0) := ha
      _ ≤ d.C T * r * (r + r) := by gcongr; exact hr.2.1
      _ = _ := by ring

/-- These means normalize φ. No uniformity is needed here. -/
lemma normalized (h : Measured a d T φ μ) : Normalized φ where
  locallyIntegrable := h.geom.univ_locallyIntegrable
  growth := ⟨4, h.quadratic.growth⟩
  decay := by
    refine ⟨1/4, by norm_num, IsBigO.trans_isLittleO (g := fun _ => exp (-a*T)) ?_ ?_⟩
    · refine IsBigO.of_bound' ?_
      filter_upwards [eventually_ge_atTop T] with r hr
      rw [one_div_mul_eq_div, norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _),
        norm_of_nonneg (exp_pos _).le]
      exact h.move r hr
    · exact isLittleO_const_left.mpr (.inr (tendsto_abs_atTop_atTop.comp
        (tendsto_pow_atTop (by norm_num))))

lemma loud (h : Measured a d T φ μ) (ha : Atomic φ) : Loud φ := by
  obtain ⟨k,hk⟩ := d.P.power
  let c := max 1 (max (d.C T) ((4 + |T|)^k))
  have hc : d.C T ≤ c := (le_max_left ..).trans (le_max_right ..)
  refine ⟨k,c,le_max_left ..,fun y r hr => ?_⟩
  change c * (1 + log (tenor y)) ^ k ≤ r at hr
  have hm : 1 ≤ tenor y := one_le_tenor y
  have hm₀ : 0 < tenor y := by linarith
  have hm' := log_nonneg hm
  have h₁ : ell (tenor y) ≤ 1 + log (tenor y) := by
    rw [← exp_le_exp, exp_ell, abs_of_pos hm₀, exp_add, exp_log hm₀]
    nlinarith [add_one_le_exp 1]
  have hr' : d.start T y ≤ r := calc
    _ ≤ d.P (|T| + (1 + log (tenor y))) :=
          d.P.mono (add_le_add (le_abs_self T) h₁)
    _ ≤ _ := hk _ (by positivity)
    _ ≤ ((4 + |T|) * (1 + log (tenor y))) ^ k := by
          gcongr
          nlinarith [mul_nonneg (abs_nonneg T) hm']
    _ ≤ c * (1 + log (tenor y)) ^ k := by
          rw [mul_pow]; gcongr
          exact (le_max_right ..).trans (le_max_right ..)
    _ ≤ _ := hr
  have : 0 ≤ r := (d.P.nonneg _).trans hr'
  constructor
  · refine (h.geom.le_total ha (isCompact_closedBall ..) (Set.subset_univ _)).trans
      ((h.mass y r hr').trans ?_)
    change _ ≤ c * r * (r + tenor y)
    gcongr
  · refine (h.area y r hr').trans ?_
    change _ ≤ c * r^3 * (r + tenor y)
    gcongr

end Measured

structure Window (T : ℝ) (S : Finset Nat.Primes) : Prop where
  small : ∀ p : Nat.Primes, Real.log p ≤ 20*T → p ∈ S
  bound : ∀ p ∈ S, Real.log p ≤ 160*T
  large : ∃ p ∈ S, 20*T < Real.log p

lemma window_subset (V : Finset Nat.Primes) :
    ∀ᶠ T : ℝ in atTop, ∀ S, Window T S → V ⊆ S := by
  have hv : ∀ᶠ T : ℝ in atTop, ∀ p ∈ V, Real.log p ≤ 20*T := by
    rw [Finset.eventually_all]
    intro p _
    filter_upwards [eventually_ge_atTop (Real.log p / 20)] with T hT using by linarith
  filter_upwards [hv] with T hT S hS p hp using hS.small p (hT p hp)

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
