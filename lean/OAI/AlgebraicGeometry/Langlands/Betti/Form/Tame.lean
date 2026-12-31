module

public import OAI.AlgebraicGeometry.Langlands.Betti.KBase
public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Integral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
Cutoffs and finite-volume hypothesis for Hodge theory.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology Set
open scoped ContDiff

namespace Form
variable {X : Type} [TopologicalSpace X] [PlotSpace X]

/-- Uniform bound in frames. -/
def Bound (n : ℕ) (Ω a : Form X) (M : ℝ) : Prop :=
  ∀ (e : Patch X n) z, Normal Ω e z → ‖a.ev e z‖ ≤ M

/-- Smooth form of finite sup norm, no derivative condition. -/
def Bounded (n : ℕ) (Ω a : Form X) : Prop := ∃ M, 0 ≤ M ∧ Bound n Ω a M

structure Cutoffs (n : ℕ) (Ω : Form X) where
  f : ℕ → X → ℝ
  smooth (i) : PSmooth (f i)
  compact (i) : HasCompactSupport (f i)
  range (i x) : f i x ∈ Icc 0 1
  one (x) : ∀ᶠ i in atTop, f i x = 1
  δ : ℕ → ℝ
  nonneg (i) : 0 ≤ δ i
  lim : Tendsto δ atTop (𝓝 0)
  grad (i) : Bound n Ω (d (cR (smooth i))) (δ i)

variable {n : ℕ} {Ω : Form X}

lemma cutoffs_of_height [T2Space X] {g : X → ℝ} (hg : PSmooth g)
    (hc : ∀ c, IsCompact {x | g x ≤ c}) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ (e : Patch X n) z, Normal Ω e z → ‖fderiv ℝ (g ∘ e) z‖ ≤ B) :
    Nonempty (Cutoffs n Ω) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hb : ContDiff ℝ ∞ (⇑b) := b.contDiff
  obtain ⟨M,hM⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb.continuous_fderiv (by simp))
  have hm := (norm_nonneg _).trans (hM 0)
  let r (i : ℕ) : ℝ := 1 / (i + 1)
  have hr i : 0 < r i := by dsimp [r]; positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let L : Cot n →L[ℝ] Blade n := (Blade.cov.restrictScalars ℝ).toContinuousLinearMap
  let c := Complex.ofRealCLM
  let f i x := b (r i • g x)
  have hf i : PSmooth (f i) := ((psmooth_const (r i)).smul hg).post hb
  refine ⟨⟨f,hf,?_,fun i x => ⟨b.nonneg,b.le_one⟩,?_,
    fun i => ‖L‖ * (‖c‖ * (M * (r i * B))), ?_, ?_, ?_⟩⟩
  · intro i
    apply (hc (b.rOut / r i)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (hc _).isClosed
    intro x hx
    change g x ≤ _
    rw [le_div_iff₀' (hr i)]
    by_contra! hn
    apply hx
    apply b.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs, smul_eq_mul]
    exact hn.le.trans (le_abs_self _)
  · intro x
    have hl : Tendsto (fun i => r i • g x) atTop (𝓝 0) := by
      simpa using hr0.smul_const (g x)
    exact hl.eventually b.eventuallyEq_one
  · intro i
    have := hr i
    positivity
  · simpa using (((hr0.mul_const B).const_mul M).const_mul ‖c‖).const_mul ‖L‖
  · intro i e z he
    rw [cR, ev_d_c _ he.plot]
    have hd := ((hg.plot he.plot).differentiableAt (by simp)).hasFDerivAt.const_smul (r i)
    have hd' := c.hasFDerivAt.comp z (((hb.differentiable (by simp)) _).hasFDerivAt.comp z hd)
    change ‖L (fderiv ℝ (c ∘ b ∘ (r i • (g ∘ e))) z)‖ ≤ _
    rw [hd'.fderiv]
    apply (L.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (c.opNorm_comp_le _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    apply mul_le_mul (hM _) _ (norm_nonneg _) hm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr i)]
    exact mul_le_mul_of_nonneg_left (h _ _ he) (hr i).le

variable [MeasurableSpace X] [BorelSpace X] [Nice X]

/-- Complete-type Kähler setting for finite-volume harmonic theory. -/
structure Tame (n : ℕ) [PureDim X n] (Ω : Form X) : Prop extends Kaehler Ω where
  finite : LOne n (Ω ^ n)
  cutoffs : Nonempty (Cutoffs n Ω)

lemma Kaehler.tame [CompactSpace X] (h : Kaehler Ω) (n) [PureDim X n] : Tame n Ω where
  toKaehler := h
  finite := lOne_all n _
  cutoffs := by
    refine cutoffs_of_height (psmooth_const (0 : ℝ))
      (fun _ => (isClosed_le continuous_const continuous_const).isCompact) 0 le_rfl ?_
    simp [Function.comp_def]

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
