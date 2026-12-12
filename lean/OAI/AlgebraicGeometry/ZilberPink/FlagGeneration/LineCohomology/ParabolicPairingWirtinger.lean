module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Wirtinger
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Wirtinger operators for functions on the plane

Interface for the ParabolicPairing proof. Using OAI.NumberTheory.Transcendence.Geo.Analytic.Wirtinger;
compare Geo.Analytic.WirtingerPrimitive (`dm`) and PeriodBounds.SurfaceEnergy.WeakCalculus.Cauchy
(`dq`, including commuting mixed partials for smooth scalar functions).
We need some vector-valued *local* calculus.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairing
open Topology Filter Complex
open scoped ContDiff ComplexConjugate

open ContinuousLinearMap OAI.NumberTheory.Transcendence.Analytic.Wirtinger

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
variable {f g : ℂ → E} {z : ℂ} (b : Bool)

/-- Coefficient to switch between plus and minus types. -/
def ddI (b : Bool) : ℂ := if b then I else -I

def ddL (b : Bool) : (ℂ →L[ℝ] E) →L[ℝ] E :=
  (2:ℂ)⁻¹ • (apply ℝ E 1 + ddI b • apply ℝ E I)

lemma ddL_def (u : ℂ →L[ℝ] E) :
    ddL b u = (2:ℂ)⁻¹ • (u 1 + ddI b • u I) := rfl

def dd (b : Bool) (f : ℂ → E) (z : ℂ) : E := ddL b (fderiv ℝ f z)

scoped notation "∂ₚ" => dd false
scoped notation "∂ₘ" => dd true

lemma dp_def : ∂ₚ f z = plus (fderiv ℝ f z) 1 := by
  simp [dd, ddL_def, ddI, plus_apply, sub_eq_add_neg]

lemma dm_def : ∂ₘ f z = minus (fderiv ℝ f z) 1 := by
  simp [dd, ddL_def, ddI, minus_apply]

lemma fderiv_eq (v : ℂ) :
    fderiv ℝ f z v = v • ∂ₚ f z + conj v • ∂ₘ f z := by
  rw [dp_def, dm_def, ← OAI.NumberTheory.Transcendence.Analytic.Wirtinger.apply_smul, smul_eq_mul, mul_one]

lemma dm_zero (hf : DifferentiableAt ℂ f z) : ∂ₘ f z = 0 := by
  rw [dm_def, (isPlus_fderiv hf).minus_eq, zero_apply]

lemma dp_deriv {x} (hf : HasDerivAt f x z) : ∂ₚ f z = x := by
  rw [dp_def, (hf.hasFDerivAt.restrictScalars ℝ).fderiv, plus_restrictScalars]
  simp

lemma hasDerivAt_dp (hf : DifferentiableAt ℝ f z) (h : ∂ₘ f z = 0) :
    HasDerivAt f (∂ₚ f z) z := by
  have hn : minus (fderiv ℝ f z) = 0 := by
    ext1 v
    simpa [smul_eq_mul, ← dm_def, h] using minus_smul (fderiv ℝ f z) v 1
  have hd := (OAI.NumberTheory.Transcendence.Analytic.Wirtinger.differentiableAt_iff hf).mpr hn
  rw [dp_deriv hd.hasDerivAt]
  exact hd.hasDerivAt

lemma dd_congr (h : f =ᶠ[𝓝 z] g) : dd b f z = dd b g z := by
  rw [dd, dd, h.fderiv_eq]

lemma dd_congr' (h : f =ᶠ[𝓝 z] g) : dd b f =ᶠ[𝓝 z] dd b g :=
  h.eventuallyEq_nhds.mono fun _ he => dd_congr b he

lemma dd_const (x : E) : dd b (fun _ => x) z = 0 := by simp [dd]

lemma dd_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dd b (fun y => f y + g y) z = dd b f z + dd b g z := by
  rw [dd, fderiv_fun_add hf hg, map_add]; rfl

lemma dd_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dd b (fun y => f y - g y) z = dd b f z - dd b g z := by
  rw [dd, fderiv_fun_sub hf hg, map_sub]; rfl

lemma dd_neg : dd b (fun y => -f y) z = -dd b f z := by
  rw [dd, fderiv_fun_neg, map_neg]; rfl

lemma dd_mul {u v : ℂ → ℂ} (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    dd b (fun y => u y * v y) z = dd b u z * v z + u z * dd b v z := by
  simp [dd, ddL_def, fderiv_fun_mul hu hv]
  ring

lemma dd_const_mul {u : ℂ → ℂ} (hu : DifferentiableAt ℝ u z) (c : ℂ) :
    dd b (fun y => c * u y) z = c * dd b u z := by
  rw [dd_mul b (by fun_prop) hu, dd_const, zero_mul, zero_add]

lemma dd_move {r : ℝ} {c} (hf : DifferentiableAt ℝ f (c + r • z)) :
    dd b (fun y => f (c + r • y)) z = r • dd b f (c + r • z) := by
  change dd b (f ∘ fun x => c + (r • id) x) _ = _
  rw [dd, dd, (hf.hasFDerivAt.comp z
    (((hasFDerivAt_id (𝕜 := ℝ) z).const_smul r).const_add c)).fderiv,
    ← map_smul]
  congr 1
  ext1
  simp

section
variable [StarAddMonoid E] [ContinuousStar E] [StarModule ℝ E] [StarModule ℂ E]

lemma dd_star : dd b (fun y => star (f y)) z = star (dd (!b) f z) := by
  cases b <;> simp [dd, ddL_def, ddI, fderiv_star, star_smul]

omit [NormedSpace ℂ E] [StarModule ℂ E] in
lemma smooth_star (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun y => star (f y)) z :=
  (starL' ℝ).contDiff.contDiffAt.comp z hf
end

lemma dd_smooth (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (dd b f) z :=
  (ddL b).contDiff.contDiffAt.comp z (hf.fderiv_right (by simp))

lemma dd_smooth' (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dd b f) :=
  contDiff_iff_contDiffAt.mpr fun _ => dd_smooth b hf.contDiffAt

lemma dd_comm (c) (hf : ContDiffAt ℝ ∞ f z) :
    dd b (dd c f) z = dd c (dd b f) z := by
  have hd := (hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiableAt (by simp)
  have h (a) : fderiv ℝ (dd a f) z = (ddL a).comp (fderiv ℝ (fderiv ℝ f) z) :=
    ((ddL (E := E) a).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have hs := hf.isSymmSndFDerivAt (by simp) 1 I
  rw [dd, h, dd, h]
  simp only [ddL_def, comp_apply, hs]
  module

lemma dp_dm_real [StarAddMonoid E] [ContinuousStar E] [StarModule ℝ E] [StarModule ℂ E]
    (hf : ContDiffAt ℝ ∞ f z) (h : (fun y => star (f y)) =ᶠ[𝓝 z] f) :
    star (∂ₚ (∂ₘ f) z) = ∂ₚ (∂ₘ f) z := by
  have e := dd_congr true (dd_congr' false h)
  have em : ∂ₚ (fun y => star (f y)) = fun y => star (∂ₘ f y) :=
    funext fun _ => dd_star _
  rw [em, dd_star, dd_comm true false hf] at e
  exact e
