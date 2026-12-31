module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeCost
public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.MomentTriangle
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.UDual.Schur

/-!
# Tensor inequalities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory.Langlands
open _root_.MeasureTheory Filter
open Complex
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Normalized character. -/
def nchar (ρ : UDual G) (g : G) : ℂ := ρ.char g / ρ.dim

lemma nchar_continuous (ρ : UDual G) : Continuous (nchar ρ) :=
  ρ.urep.continuous_char.div_const _

lemma nchar_bound (ρ : UDual G) (g) : ‖nchar ρ g‖ ≤ 1 := by
  rw [nchar,norm_div,norm_natCast]
  exact (div_le_one (by exact_mod_cast ρ.dim_pos)).mpr (ρ.urep.norm_char_le _)

lemma nchar_prod {X Y T : UDual G} (e : X.val * Y.val = T.val) (g) :
    nchar T g = nchar X g * nchar Y g := by
  change T.val.char g / T.val.dim = _
  rw [← e,URep.Class.char_mul,URep.Class.dim_mul,Nat.cast_mul,Pi.mul_apply,mul_div_mul_comm]
  rfl

variable [MeasurableSpace G] {X Y T : UDual G}

lemma integral_nchar (μ : Measure G) (ρ : UDual G) :
    (∫ g, nchar ρ g ∂μ) = charMoment μ ρ :=
  integral_div _ _

/-- Simultaneous approximation of real character gaps by a scalar multiple of
the moment deficits of a probability. -/
def MomentGaps (δ : UDual G → ℝ) : Prop :=
  ∃ (μ : ℕ → Measure G) (c : ℕ → ℝ),
    (∀ n, 0 ≤ c n ∧ IsProbabilityMeasure (μ n) ∧
      IsCentralMeasure (μ n) ∧ mapOrZero (·⁻¹) (μ n) = μ n) ∧
    ∀ ρ, Tendsto (fun n => c n * (1 - (charMoment (μ n) ρ).re)) atTop (𝓝 (δ ρ))

lemma momentGaps_limit {D : ℕ → UDual G → ℝ} {d : ℕ → ℝ} {δ : UDual G → ℝ}
    (h : ∀ n, HasResolvent (D n) (d n))
    (lim : ∀ ρ, Tendsto (fun n => D n ρ - d n) atTop (𝓝 (δ ρ))) :
    MomentGaps δ := by
  let a n := |d n| + (n : ℝ) + 1
  have ha n : |d n| < a n := by unfold a; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  choose μ prob cen inv e using fun n => (h n).exists_measure (a n) (ha n)
  let c n := a n + d n
  have hc (n : ℕ) : (n : ℝ) < c n := by unfold c a; linarith [neg_abs_le (d n)]
  refine ⟨μ,c,fun n => ⟨(Nat.cast_nonneg _).trans (hc n).le,prob n,cen n,inv n⟩,fun ρ => ?_⟩
  simp_rw [e, ofReal_re]
  have hd (n : ℕ) : (n : ℝ) < a n + D n ρ := (hc n).trans_le
    (add_le_add_right ((h n).le _) _)
  have k := (lim ρ).div_atTop (tendsto_atTop_mono (fun n => (hd n).le) tendsto_natCast_atTop_atTop)
  have t := (lim ρ).mul ((tendsto_const_nhds (x := (1:ℝ))).sub k)
  rw [sub_zero,mul_one] at t
  refine t.congr (fun n => ?_)
  have ne := ((Nat.cast_nonneg _).trans_lt (hd n)).ne'
  unfold c
  field_simp
  ring

lemma HasResolvent.momentGaps {D : UDual G → ℝ} {d} (h : HasResolvent D d) :
    MomentGaps (fun ρ => D ρ - d) :=
  momentGaps_limit (fun _ => h) (fun _ => tendsto_const_nhds)

variable [CompactSpace G] [BorelSpace G]

lemma integral_nchar_re (μ : Measure G) [IsFiniteMeasure μ] (ρ : UDual G) :
    (∫ g, (nchar ρ g).re ∂μ) = (charMoment μ ρ).re := by
  rw [← integral_nchar]
  exact integral_re ((nchar_continuous ρ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

lemma charMoment_real_factor (μ : Measure G) [IsProbabilityMeasure μ]
    (e : X.val * Y.val = T.val) (hr : ∀ g, (Y.char g).im = 0) :
    |(charMoment μ T).re - (charMoment μ Y).re| ≤ 1 - (charMoment μ X).re := by
  have hi (ρ) : Integrable (fun g => (nchar ρ g).re) μ :=
    (continuous_re.comp (nchar_continuous ρ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_nchar_re,← integral_nchar_re,← integral_nchar_re,← integral_sub (hi _) (hi _)]
  calc
    _ ≤ ∫ g, 1 - (nchar X g).re ∂μ := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((integrable_const _).sub (hi X)) ?_
      filter_upwards with g
      have l := (re_le_norm _).trans (nchar_bound X g)
      have him : (nchar Y g).im = 0 := by simp [nchar,hr]
      rw [nchar_prod e,mul_re,him,mul_zero,sub_zero,← sub_one_mul, Real.norm_eq_abs,
        abs_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]
      exact mul_le_of_le_one_right (sub_nonneg.mpr l)
        ((abs_re_le_norm _).trans (nchar_bound ..))
    _ = _ := by rw [integral_sub (integrable_const _) (hi X)]; simp

variable {δ : UDual G → ℝ}

lemma MomentGaps.real_factor (h : MomentGaps δ)
    (e : X.val * Y.val = T.val) (hr : ∀ g, (Y.char g).im = 0) :
    |δ T - δ Y| ≤ δ X := by
  obtain ⟨μ,c,p,l⟩ := h
  refine le_of_tendsto_of_tendsto' ((l T).sub (l Y)).abs (l X) (fun n => ?_)
  have := (p n).2.1
  rw [← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_of_nonneg (p n).1,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (charMoment_real_factor _ e hr) (p n).1

variable [IsTopologicalGroup G]

lemma MomentGaps.triangle (h : MomentGaps δ) (hm : 0 < (X.val * Y.val).mult T) :
    |Real.sqrt (δ X) - Real.sqrt (δ Y)| ≤ Real.sqrt (δ T) ∧
    Real.sqrt (δ T) ≤ Real.sqrt (δ X) + Real.sqrt (δ Y) := by
  obtain ⟨μ,c,p,l⟩ := h
  constructor
  · refine le_of_tendsto_of_tendsto' ((l X).sqrt.sub (l Y).sqrt).abs (l T).sqrt (fun n => ?_)
    have := (p n).2.1
    simp_rw [Real.sqrt_mul (p n).1]
    rw [← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((p n).2.2.1.moment_triangle hm).1 (Real.sqrt_nonneg _)
  · refine le_of_tendsto_of_tendsto' (l T).sqrt ((l X).sqrt.add (l Y).sqrt) (fun n => ?_)
    have := (p n).2.1
    simp_rw [Real.sqrt_mul (p n).1]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((p n).2.2.1.moment_triangle hm).2 (Real.sqrt_nonneg _)

namespace IsSpectrum
variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G}

omit [CompactSpace G] [BorelSpace G] [IsTopologicalGroup G] in
lemma deltaGaps (hs : IsSpectrum S h) : MomentGaps (modeDelta S h) := by
  unfold modeDelta costStar
  rw [← hs.scalar.measure_absolute hs.sparse]
  exact (hs.resolvent _ pulseStar_shortTest).momentGaps

/-- P1 modes:tensor. -/
lemma delta_triangle (hs : IsSpectrum S h) (hm : 0 < (X.val * Y.val).mult T) :
    let d ρ := Real.sqrt (modeDelta S h ρ)
    |d X - d Y| ≤ d T ∧ d T ≤ d X + d Y :=
  hs.deltaGaps.triangle hm

private lemma sq_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : Real.sqrt z ≤ Real.sqrt x + Real.sqrt y) :
    z ≤ 2 * (x+y) := by
  have k := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  linarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx,
    Real.sq_sqrt hy, Real.sq_sqrt hz]

lemma cost_tensor (hs : IsSpectrum S h)
    (hx : X ≠ 1) (hy : Y ≠ 1) (ht : T ≠ 1) (e : X.val * Y.val = T.val) :
    modeCost S h T ≤ 2 * (modeCost S h X + modeCost S h Y) - 3 * costStar := by
  classical
  have hm : 0 < (X.val * Y.val).mult T := by rw [e,URep.Class.mult_val]; simp
  have g := hs.modeDelta_nonneg
  have k := sq_le (g X) (g Y) (g T) (hs.delta_triangle hm).2
  rw [modeDelta_eq _ _ hx, modeDelta_eq _ _ hy, modeDelta_eq _ _ ht] at k
  linarith

omit [IsTopologicalGroup G] in
lemma cost_tensor_real (hs : IsSpectrum S h)
    (hy : Y ≠ 1) (ht : T ≠ 1) (e : X.val * Y.val = T.val)
    (hr : ∀ g, (Y.char g).im = 0) :
    |modeCost S h T - modeCost S h Y| ≤ modeDelta S h X := by
  have k := hs.deltaGaps.real_factor e hr
  rwa [modeDelta_eq _ _ ht,modeDelta_eq _ _ hy,sub_sub_sub_cancel_right] at k

end IsSpectrum
end OAI.NumberTheory.Langlands.ArithmeticIntersections
