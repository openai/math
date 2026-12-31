module

public import OAI.Analysis.VectorCalculus.Matrix
public import OAI.Analysis.HeatKernel.Definition
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions


open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis

@[expose] public noncomputable section

open _root_.MeasureTheory Filter Set
open scoped Topology ENNReal Real

namespace HeatKernel

open scoped FastVector

/-- As `Leb`, allowing general spatial dimension. -/
abbrev KernelOperators.Space (d : ℕ) (p : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E] :=
  ↥(Lp E p (volume : Measure (V d)))

open KernelOperators

/-- Lebesgue space over spatial ℝ³. -/
abbrev Leb (p : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E] :=
  ↥(Lp E p (volume : Measure R3))

/-! Optional instance shortcuts. Suggested: `open scoped FastVector FastLp`. -/

namespace FastLp

variable {p : ENNReal} [Fact (1 ≤ p)] {E : Type*} [NormedAddCommGroup E]
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
cached_group high (Lp E p μ)

variable {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E]
cached_action high 𝕜 (Lp E p μ)

variable [CompleteSpace E]
cached_instances high (Lp E p μ) [] [CompleteSpace]

end FastLp

open scoped FastLp

section translation

variable (𝕜 : Type) [RCLike 𝕜] {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Translation: plus convention, see `translateLp_ae`. -/
def translateLp (a : V d) : Space d p E →ₗᵢ[𝕜] Space d p E :=
  Lp.compMeasurePreservingₗᵢ 𝕜 _ (measurePreserving_add_right volume a)

theorem translateLp_ae (a : V d) (f : Space d p E) :
    translateLp 𝕜 a f =ᵐ[volume] fun x => f (x + a) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume a)

end translation

namespace KernelOperators

variable (𝕜 : Type) [RCLike 𝕜] {d : ℕ} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

open Classical in
/-- Totalized lift of a function operator; agrees with it a.e. if possible. -/
def liftLp (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (T : (V d → E) → V d → F) : Space d p E →L[𝕜] Space d q F :=
  if h : ∃ S : Space d p E →L[𝕜] Space d q F, ∀ f, S f =ᵐ[volume] T f
  then h.choose else 0

end KernelOperators

section Operators

variable {𝕜 : Type} [RCLike 𝕜]
variable (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Heat on Lebesgue spaces. Use for exponents `1 ≤ p ≤ q`, target Banach,
`re z > 0` (or `z = 0` if `p = q`). -/
def heatLp {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    (z : 𝕜) : Space d p E →L[𝕜] Space d q E :=
  liftLp 𝕜 p q (heat z)

/-- Stokes-divergence on Lebesgue spaces; use for `1 ≤ p ≤ q`, `re z > 0`. -/
def stokesLp (z : 𝕜) :
    Leb p (Mat 3 3 𝕜) →L[𝕜] Leb q (V 3 𝕜) :=
  liftLp 𝕜 p q (stokes z)

/-- Gaussian evaluated at a complex shift. -/
def gaussShift (z : ℂ) (b : C3) (x : R3) : ℂ :=
  (Complex.sqrt (4 * π * z))⁻¹ ^ 3 *
    Complex.exp (-(∑ i, ((x i : ℂ) + b i) ^ 2) / (4 * z))

def heatShiftLp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (z : ℂ) (b : C3) : Leb p E →L[ℂ] Leb q E :=
  liftLp ℂ p q (fun f =>
    convolution (gaussShift z b) f (ContinuousLinearMap.lsmul ℂ ℂ) volume)

def stokesShiftLp (z : ℂ) (b : C3) :
    Leb p (Mat 3 3 ℂ) →L[ℂ] Leb q C3 :=
  (heatShiftLp q q (z / 2) b).comp (stokesLp p q (z / 2))

end Operators

/-! ## Bounded continuous representatives -/

open scoped BoundedContinuousFunction

open Classical in
/-- Bounded continuous representative, if one exists; else zero. -/
def contRep {d : ℕ} {E : Type} [NormedAddCommGroup E] {p : ℝ≥0∞}
    (f : Space d p E) : BoundedContinuousFunction (V d) E :=
  if h : ∃ g : BoundedContinuousFunction (V d) E, g =ᵐ[volume] f then h.choose else 0

variable {d : ℕ} {E : Type} [NormedAddCommGroup E]

theorem contRep_eq {p : ℝ≥0∞} {f : Space d p E} {g : V d →ᵇ E}
    (h : f =ᵐ[volume] g) : contRep f = g := by
  have ex : ∃ u : V d →ᵇ E, u =ᵐ[volume] f := ⟨g, h.symm⟩
  rw [contRep, dite_eq_left ex]
  exact DFunLike.coe_fn_eq.mp <|
    (ex.choose.continuous.ae_eq_iff_eq volume g.continuous).mp (ex.choose_spec.trans h)

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem ae_norm_le_lpTop (f : Lp E ⊤ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  simp only [← enorm_le_iff_norm_le, Lp.enorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact ae_le_eLpNormEssSup (μ := μ) (f := (f : _ → E))

theorem norm_lpTop_le {f : Lp E ⊤ μ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  rw [← ENNReal.ofReal_le_ofReal_iff hC, ofReal_norm, Lp.enorm_def,
    eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact eLpNormEssSup_le_of_ae_bound h

theorem norm_le_lpTop [TopologicalSpace α] [μ.IsOpenPosMeasure]
    {f : Lp E ⊤ μ} {g : α → E} (h : f =ᵐ[μ] g) (hg : Continuous g) (x : α) :
    ‖g x‖ ≤ ‖f‖ := by
  have ae : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f‖ := by
    filter_upwards [h, ae_norm_le_lpTop f] with x hx hx' using hx ▸ hx'
  exact (isClosed_le hg.norm continuous_const).closure_subset (Measure.dense_of_ae ae x)

theorem norm_eq_lpTop [TopologicalSpace α] [μ.IsOpenPosMeasure]
    {f : Lp E ⊤ μ} {g : α →ᵇ E} (h : f =ᵐ[μ] g) : ‖g‖ = ‖f‖ := by
  refine le_antisymm ((g.norm_le (norm_nonneg _)).2 ?_) (norm_lpTop_le (norm_nonneg _) ?_)
  · exact norm_le_lpTop h g.continuous
  · exact h.mono fun x hx => hx.symm ▸ g.norm_coe_le_norm x
end

theorem coe_contRep_eq {f : Space d ⊤ E} {g : V d → E}
    (h : f =ᵐ[volume] g) (hg : Continuous g) : (contRep f : V d → E) = g :=
  DFunLike.coe_fn_eq.mpr (contRep_eq (g := BoundedContinuousFunction.ofNormedAddCommGroup
    g hg _ (norm_le_lpTop h hg)) h)

theorem norm_contRep_le (f : Space d ⊤ E) : ‖contRep f‖ ≤ ‖f‖ := by
  rw [contRep]
  split_ifs with h
  · exact (norm_eq_lpTop h.choose_spec.symm).le
  · exact (norm_zero.trans_le (norm_nonneg _))

theorem norm_contRep_apply_le (f : Space d ⊤ E) (x : V d) : ‖contRep f x‖ ≤ ‖f‖ :=
  ((contRep f).norm_coe_le_norm x).trans (norm_contRep_le f)

variable (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E]

/-- Isometric embedding of bounded continuous functions into L∞. -/
def bcfToLp : (V d →ᵇ E) →ₗᵢ[𝕜] Space d ⊤ E where
  toFun g := g.memLp_top.toLp g
  map_add' g g' := g.memLp_top.toLp_add g'.memLp_top
  map_smul' c g := g.memLp_top.toLp_const_smul c
  norm_map' g := (norm_eq_lpTop g.memLp_top.coeFn_toLp).symm

theorem bcfToLp_ae (g : V d →ᵇ E) : bcfToLp 𝕜 g =ᵐ[volume] g :=
  g.memLp_top.coeFn_toLp

@[simp] theorem contRep_bcfToLp (g : V d →ᵇ E) :
    contRep (bcfToLp 𝕜 g) = g :=
  contRep_eq (bcfToLp_ae 𝕜 g)

end HeatKernel

end

end OAI.Analysis
