module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Rates
import OAI.LieTheory.Langlands.Deriv
import OAI.LieTheory.Langlands.Ops
import OAI.NumberTheory.Langlands.CompactLieBasic
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.TimeGroup.Test
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A lagged smooth ramp and derivative bounds
-/

@[expose] public section

noncomputable section

open scoped ContDiff
open Set Function

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open LieTheory.Langlands

open TimeGroup

/-- Smooth approximation of the positive part, lagged by δ/2. -/
structure Lag (δ : ℝ) where
  fn : ℝ → ℝ
  pos : 0 < δ
  smooth : ContDiff ℝ ∞ fn
  deriv_bound (x) : |deriv fn x| ≤ 1
  mono : Monotone fn
  nonneg (x) : 0 ≤ fn x
  low (x) : x - δ ≤ fn x
  high (x) : fn x ≤ max (x - δ/2) 0

theorem exists_lag {δ : ℝ} (pos : 0 < δ) : Nonempty (Lag δ) := by
  let s := δ/2
  let g (x : ℝ) := Real.smoothTransition ((x-s)/s)
  let f (x : ℝ) := ∫ t in s..x, g t
  have sp : 0 < s := half_pos pos
  have cg : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have gn x : 0 ≤ g x := Real.smoothTransition.nonneg _
  have gu x : g x ≤ 1 := Real.smoothTransition.le_one _
  have int x y := cg.continuous.intervalIntegrable x y (μ := MeasureTheory.volume)
  have hd x : HasDerivAt f (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (int s x)
      (cg.continuous.stronglyMeasurableAtFilter _ _) cg.continuous.continuousAt
  have de : deriv f = g := funext fun x => (hd x).deriv
  have split x y : f y = f x + ∫ t in x..y, g t :=
    (intervalIntegral.integral_add_adjacent_intervals (int s x) (int x y)).symm
  have mono : Monotone f := by
    intro x y h
    rw [split x y]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg h (fun t _ => gn t))
  have z {x} (h : x ≤ s) : f x = 0 := by
    have a : f x = ∫ _t in s..x, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_ge h]
      exact fun t ht => Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) sp.le)
    simpa using a
  have fn x : 0 ≤ f x := (z (min_le_left s x)).symm.trans_le (mono (min_le_right ..))
  refine ⟨⟨f,pos,?_,?_,mono,fn,?_,?_⟩⟩
  · rw [contDiff_infty_iff_deriv,de]
    exact ⟨fun x => (hd x).differentiableAt,cg⟩
  · intro x
    rw [de,abs_of_nonneg (gn x)]
    exact gu x
  · intro x
    rcases le_total x δ with l|l
    · exact (sub_nonpos.mpr l).trans (fn x)
    have a : (∫ t in δ..x, g t) = ∫ _t in δ..x, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le l]
      intro t ht
      apply Real.smoothTransition.one_of_one_le
      rw [le_div_iff₀ sp]
      dsimp [s]
      linarith [ht.1]
    rw [split δ x,a,intervalIntegral.integral_const,smul_eq_mul,mul_one]
    exact le_add_of_nonneg_left (fn δ)
  · intro x
    rcases le_total x s with l|l
    · rw [z l]
      exact le_max_right ..
    apply le_max_of_le_left
    have a := intervalIntegral.integral_mono_on l (int s x) intervalIntegrable_const
      (fun t _ => gu t)
    simpa [s] using a

theorem Lag.lag {δ x} (L : Lag δ) (p : 0 < L.fn x) : L.fn x ≤ x - δ/2 :=
  (le_max_iff.mp (L.high x)).resolve_right p.not_ge

namespace differential

variable {H : Type*} [Group H] [TopologicalSpace H] [IsMatrixLie H] {f g : H → ℝ}

omit [IsMatrixLie H] in
theorem path (hf : Smooth f) (x : H) (v : LieAlg H) :
    HasDerivAt (fun t : ℝ => f (x * LieAlg.exp (t • v))) (leftD f x v) 0 :=
  (hf.isCAt x).hasDerivAt (by simp) v

theorem mul (hf : Smooth f) (hg : Smooth g) (x : H) (v : LieAlg H) :
    leftD (fun y => f y * g y) x v = leftD f x v * g x + f x * leftD g x v := by
  simpa using (path (hf.mul hg) x v).unique ((path hf x v).mul (path hg x v))

theorem post (hf : Smooth f) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (x : H) (v : LieAlg H) :
    leftD (fun y => a (f y)) x v = deriv a (f x) * leftD f x v := by
  simpa using (path (hf.postcomp ha) x v).unique
    (((ha.differentiable (by simp)) _).hasDerivAt.comp 0 (path hf x v))

theorem min_zero (hf : Smooth f) {x : H} (low : ∀ y, f x ≤ f y) : leftD f x = 0 := by
  ext v
  have h : IsLocalMin (fun t : ℝ => f (x * LieAlg.exp (t • v))) 0 := by
    exact Filter.Eventually.of_forall fun t => by simpa using low (x * LieAlg.exp (t • v))
  exact h.hasDerivAt_eq_zero (path hf x v)

end differential

/-- Standard time slab (support for inputs). -/
def slab (G : Type*) : Set (TimeGroup G) := {x | x.1.toAdd ∈ Icc (-1) 1}

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]

omit [Group G] [IsMatrixLie G] in
theorem compact_slab [CompactSpace G] : IsCompact (slab G) :=
  isProperMap_time.isCompact_preimage isCompact_Icc

/-- Apply lagged positive part at level b. -/
def Lag.raw {δ} (L : Lag δ) (φ : TimeGroup G → ℝ) (b : ℝ) :=
  fun x => L.fn (φ x - b)

/-- Inverse scale. -/
def wt (x : TimeGroup G) := (scale x)⁻¹

theorem smooth_wt : Smooth (wt (G := G)) := by
  have a : ContDiff ℝ ∞ (fun t : ℝ => (Real.exp t)⁻¹) := by
    fun_prop (disch := simp)
  exact smooth_time.postcomp a

/-- Bound for charging derivatives of the weighted profile. -/
structure WtBound (G : Type*) [Group G] [TopologicalSpace G] (M : ℝ) : Prop where
  one_le : 1 ≤ M
  bound (x : TimeGroup G) : x ∈ slab G → ‖leftD wt x‖ + wt x ≤ M

theorem exists_wtBound [CompactSpace G] : ∃ M, WtBound G M := by
  have cv : Continuous (leftD (wt (G := G))) :=
    (smooth_wt.leftD (m := ∞) (by simp)).continuous
  obtain ⟨m,b⟩ := (compact_slab.image (cv.norm.add smooth_wt.continuous)).bddAbove
  exact ⟨max m 1,le_max_right ..,fun x hx =>
    (b (mem_image_of_mem _ hx)).trans (le_max_left ..)⟩

namespace Lag

variable {δ A b : ℝ} (L : Lag δ) {φ : TimeGroup G → ℝ}

omit [IsMatrixLie G] in
theorem smooth_raw (p : Input A φ) (b) : Smooth (L.raw φ b) :=
  (p.smooth.sub isC_const).postcomp L.smooth

omit [IsMatrixLie G] in
theorem raw_le (p : Input A φ) (hb : 0 ≤ b) (x) : L.raw φ b x ≤ φ x := by
  exact (L.high _).trans (max_le (by linarith [L.pos]) (p.bounds x).1)

omit [IsMatrixLie G] in
theorem raw_supp (p : Input A φ) (hb : 0 ≤ b) : support (L.raw φ b) ⊆ slab G := by
  intro x hx
  apply p.supp
  exact ne_of_gt ((lt_of_le_of_ne (L.nonneg _) hx.symm).trans_le (L.raw_le p hb x))

theorem diff_raw (p : Input A φ) (b x v) :
    |leftD (L.raw φ b) x v| ≤ |leftD φ x v| := by
  have he : leftD (fun y => φ y - b) x v = leftD φ x v :=
    (differential.path (p.smooth.sub isC_const) x v).unique
      ((differential.path p.smooth x v).sub_const b)
  have eq : leftD (L.raw φ b) x v = _ :=
    differential.post (p.smooth.sub (isC_const (c := b))) L.smooth x v
  rw [eq,he,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (L.deriv_bound _)

theorem norm_raw (p : Input A φ) (b x) : ‖leftD (L.raw φ b) x‖ ≤ A := by
  apply le_trans _ (p.deriv x)
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
    (L.diff_raw p b x v).trans ((leftD φ x).le_opNorm v)

theorem norm_weighted (p : Input A φ) (ha : 1 ≤ A) {M} (k : WtBound G M) (hb : 0 ≤ b) (x) :
    ‖leftD (fun x => wt x * L.raw φ b x) x‖ ≤ M*A := by
  have pos y : 0 ≤ wt (G := G) y := inv_nonneg.mpr (scale_pos _).le
  have nn y : 0 ≤ L.raw φ b y := L.nonneg _
  have pa := zero_le_one.trans ha
  have ma := mul_nonneg (zero_le_one.trans k.one_le) pa
  by_cases z : L.raw φ b x = 0
  · rw [differential.min_zero (smooth_wt.mul (L.smooth_raw p b))
      (fun y => by rw [z, mul_zero]; exact mul_nonneg (pos y) (nn y)), norm_zero]
    exact ma
  apply ContinuousLinearMap.opNorm_le_bound _ ma
  intro v
  rw [differential.mul smooth_wt (L.smooth_raw p b)]
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (nn x), Real.norm_of_nonneg (pos x)]
  calc
    _ ≤ (‖leftD wt x‖ * ‖v‖) * A + wt x * (A * ‖v‖) :=
      add_le_add
        (mul_le_mul ((leftD wt x).le_opNorm v)
          ((L.raw_le p hb x).trans ((p.bounds x).2.trans ha)) (nn x) (by positivity))
        (mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm ..).trans
            (mul_le_mul_of_nonneg_right (L.norm_raw p b x) (norm_nonneg _))) (pos x))
    _ = (‖leftD wt x‖ + wt x) * A * ‖v‖ := by ring
    _ ≤ _ := by gcongr; exact k.bound x (L.raw_supp p hb z)

end Lag
end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
