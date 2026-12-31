module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatTone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Norm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

/-!
# Auxiliary lemmas on continuous periodic fields

Basic properties, especially the torus L² norm (`mass`).
`CPer.mass_slice` is slicing/Fubini. `rss_mass` interchanges finite
summation with `mass` (both ℓ²). Also elementary lemmas for `Sample`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive

public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter

namespace Torus

variable {d : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {f g : X d → E} {h : X d → F}

namespace CPer

lemma const (x : E) : CPer (fun _ : X d => x) := ⟨continuous_const, per_const x⟩

lemma zero : CPer (0 : X d → E) := const 0

lemma add (hf : CPer f) (hg : CPer g) : CPer (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

lemma neg (hf : CPer f) : CPer (-f) := ⟨hf.1.neg, hf.2.neg⟩

lemma sub (hf : CPer f) (hg : CPer g) : CPer (f - g) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

lemma smul [NormedSpace ℝ E] (hf : CPer f) (c : ℝ) : CPer (c • f) :=
  ⟨hf.1.const_smul c, hf.2.const_smul c⟩

lemma map (hf : CPer f) {g : E → F} (hg : Continuous g) : CPer (fun x => g (f x)) :=
  ⟨hg.comp hf.1, hf.2.comp _⟩

lemma translate (hf : CPer f) (a : X d) : CPer (fun x => f (x+a)) :=
  ⟨hf.1.comp (continuous_id.add continuous_const), hf.2.translate a⟩

lemma clm [NormedSpace ℝ E] [NormedSpace ℝ F] (hf : CPer f) (L : E →L[ℝ] F) :
    CPer (fun x => L (f x)) := hf.map L.continuous

lemma apply [NormedSpace ℝ E] [NormedSpace ℝ F]
    {L : X d → E →L[ℝ] F} (hL : CPer L) (hf : CPer f) :
    CPer (fun x => L x (f x)) :=
  ⟨hL.1.clm_apply hf.1, hL.2.map₂ hf.2 (· <| ·)⟩

lemma sum {ι : Type*} {s : Finset ι} {u : ι → X d → E}
    (hu : ∀ i ∈ s, CPer (u i)) : CPer (fun x => ∑ i ∈ s, u i x) :=
  ⟨continuous_finsetSum _ (fun i hi => (hu i hi).1),
   fun x k => Finset.sum_congr rfl fun i hi => (hu i hi).2 x k⟩

lemma slice {f : X (d+1) → E} (hf : CPer f) (t : ℝ) :
    CPer (fun y => f (X.cons t y)) :=
  ⟨hf.1.comp (X.continuous_cons.comp (continuous_const.prodMk continuous_id)), hf.2.xslice t⟩

end CPer

lemma mass_nonneg (f : X d → E) : 0 ≤ mass f := Real.sqrt_nonneg _

lemma mass_sq (f : X d → E) : mass f ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ d :=
  Real.sq_sqrt <| integral_nonneg fun _ => sq_nonneg _

lemma mass_const (c : E) : mass (fun _ : X d => c) = ‖c‖ := by simp [mass]

@[simp] lemma mass_zero : mass (0 : X d → E) = 0 := (mass_const 0).trans norm_zero

lemma mass_smul [NormedSpace ℝ E] (c : ℝ) (f : X d → E) :
    mass (c • f) = |c| * mass f := by
  simp [mass, norm_smul, mul_pow, integral_const_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]

lemma mass_mono (hf : Continuous f) (hh : Continuous h)
    (he : ∀ x, ‖f x‖ ≤ ‖h x‖) : mass f ≤ mass h :=
  Real.sqrt_le_sqrt <| integral_mono (integrable_μ (hf.norm.pow _))
    (integrable_μ (hh.norm.pow _)) fun x => pow_le_pow_left₀ (norm_nonneg _) (he x) _

lemma mass_le (hf : Continuous f) {r : ℝ} (h : ∀ x, ‖f x‖ ≤ r) : mass f ≤ r := by
  have hr := (norm_nonneg _).trans (h 0)
  simpa only [mass_const, Real.norm_of_nonneg hr] using mass_mono hf
    (continuous_const (y := r)) (fun x => (h x).trans (le_abs_self _))

lemma mass_le_mul (hf : Continuous f) (hh : Continuous h) {c : ℝ}
    (hc : 0 ≤ c) (he : ∀ x, ‖f x‖ ≤ c * ‖h x‖) : mass f ≤ c * mass h := by
  refine (mass_mono hf (continuous_const.mul hh.norm)
    (fun x => (he x).trans (le_abs_self _))).trans ?_
  unfold mass
  simp [mul_pow, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

lemma CPer.mass_translate (hf : CPer f) (a : X d) :
    mass (fun x => f (x+a)) = mass f :=
  congrArg Real.sqrt ((hf.2.comp (fun b => ‖b‖ ^ 2)).integral_add a)

lemma mass_eq_lpNorm (hf : Continuous f) : mass f = lpNorm f 2 (μ d) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hf.aestronglyMeasurable,
    mass, Real.sqrt_eq_rpow]
  norm_num

lemma mass_add (hf : Continuous f) (hg : Continuous g) :
    mass (f+g) ≤ mass f + mass g := by
  rw [mass_eq_lpNorm (hf.add hg), mass_eq_lpNorm hf, mass_eq_lpNorm hg]
  exact lpNorm_add_le (memLp_μ hf _) (by norm_num)

section slice
variable {u : X (d+1) → E}

lemma CPer.continuous_mass_slice (hu : CPer u) :
    Continuous (fun t => mass fun y => u (X.cons t y)) := by
  unfold mass
  apply Continuous.sqrt
  apply continuous_integral_μ
  exact (hu.1.comp X.continuous_cons).norm.pow _

/-- Slice formula written as the average over space first (a convenient
version that uses only the torus measures). -/
lemma CPer.by_slice [NormedSpace ℝ E] [CompleteSpace E] (hu : CPer u) :
    ∫ x, u x ∂μ (d+1) =
    ∫ x : X (d+1), ∫ y, u (X.cons (x 0) y) ∂μ d ∂μ (d+1) := by
  have hh (x : X (d+1)) : (∫ y, u (X.cons (x 0) y) ∂μ d) =
      ∫ y, u (x + X.cons 0 y) ∂μ d := by
    rw [← (hu.slice (x 0)).2.integral_add x.tail]
    refine integral_congr_ae (.of_forall fun y => congrArg u ?_)
    apply X.ext_tail <;> simp [add_comm]
  simp_rw [hh]
  rw [integral_integral_swap]
  · simp [hu.2.integral_add]
  obtain ⟨c, _, hc⟩ := hu.2.bounded hu.1
  refine (integrable_const c).mono' ?_ (.of_forall fun _ => hc _)
  exact (hu.1.comp (by fun_prop)).aestronglyMeasurable

lemma CPer.mass_slice (hu : CPer u) :
    mass (fun x : X (d+1) => mass (fun y => u (X.cons (x 0) y))) = mass u := by
  rw [mass]
  simp only [Real.norm_eq_abs, sq_abs, mass_sq]
  exact congrArg Real.sqrt ((hu.map (continuous_norm.pow 2)).by_slice).symm

end slice

end Torus

namespace First.Stat
open Torus

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
variable {d : ℕ} {f : ι → X d → E}

lemma rss_continuous (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => rss fun i => f i x) :=
  continuous_rss.comp (continuous_pi hf)

lemma rss_mass (hf : ∀ i, Continuous (f i)) :
    rss (fun i => mass (f i)) = mass (fun x => rss fun i => f i x) := by
  rw [rss]
  conv_rhs => rw [mass]
  simp only [Real.norm_eq_abs, sq_abs, mass_sq, rss_sq]
  rw [integral_finsetSum]
  exact fun i _ => integrable_μ ((hf i).norm.pow 2)

variable [NormedSpace ℝ E] {s : (X d → E) → ι → ℂ}

lemma Sample.zero (hs : Sample s) : s 0 = 0 := by
  simpa using hs.smul 0 CPer.zero

lemma Sample.sub (hs : Sample s) {f g} (hf : CPer f) (hg : CPer g) :
    s (f-g) = s f - s g := by
  have := hs.add (hf.sub hg) hg
  rwa [sub_add_cancel, eq_comm, ← eq_sub_iff_add_eq] at this

lemma Sample.sum (hs : Sample s) {κ : Type*} {t : Finset κ} {u : κ → X d → E}
    (hu : ∀ i ∈ t, CPer (u i)) :
    s (fun x => ∑ i ∈ t, u i x) = ∑ i ∈ t, s (u i) := by
  rw [← Finset.sum_fn]
  exact map_sum_on CPer s CPer.add CPer.zero hs.add hu

end First.Stat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
