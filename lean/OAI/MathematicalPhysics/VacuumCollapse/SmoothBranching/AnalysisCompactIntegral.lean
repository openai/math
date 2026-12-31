module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating a compact integral

Joint regularity near `{x} × K` for compact `K` implies regularity of the integral over `K`,
and derivatives in the parameter can be taken under the integral sign.
We first differentiate once using domination on a neighborhood obtained by compactness.
We can then induct with values in a space of continuous linear maps.

See `hasFDerivAt_setIntegral_compact`, `iteratedFDeriv_setIntegral_compact`,
`contDiffAt_setIntegral_compact`, and `hasDerivAt_setIntegral_compact`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped ContDiff

universe u
variable {X E : Type u} {Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : X → Y → E} {x : X} {K : Set Y} {n : ℕ∞ω}

private def Joint (n : ℕ∞ω) (K : Set Y) (f : X → Y → E) (x : X) : Prop :=
  ∀ y ∈ K, ContDiffAt ℝ n (fun p : X × Y => f p.1 p.2) (x, y)

private theorem Joint.evt (h : Joint n K f x) (hK : IsCompact K) (hn : n ≠ ∞) :
    ∀ᶠ z in 𝓝 x, Joint n K f z :=
  hK.eventually_forall_of_forall_eventually fun y hy => (h y hy).eventually hn

private theorem Joint.cont (h : Joint n K f x) : ContinuousOn (f x) K :=
  fun y hy =>
    ((h y hy).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

private theorem Joint.flip (h : Joint n K f x) (y : Y) (hy : y ∈ K) :
    ContDiffAt ℝ n (fun z => f z y) x :=
  (h y hy).comp x (contDiffAt_id.prodMk contDiffAt_const)

private theorem Joint.bound (h : Joint n K f x) (hK : IsCompact K) :
    ∃ M, ∀ᶠ z in 𝓝 x, ∀ y ∈ K, ‖f z y‖ ≤ M := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn h.cont
  refine ⟨C + 1, hK.eventually_forall_of_forall_eventually fun y hy => ?_⟩
  exact (h y hy).continuousAt.norm (ge_mem_nhds ((hC y hy).trans_lt (lt_add_one _)))

private theorem Joint.diff {m : ℕ∞ω} (h : Joint n K f x) (hm : m + 1 ≤ n) :
    Joint m K (fun z y => fderiv ℝ (fun w => f w y) z) x := by
  intro y hy
  refine ContDiffAt.fderiv (f := fun p : X × Y => fun w => f w p.2) ?_ contDiffAt_fst hm
  exact (h y hy).comp ((x, y), x) (contDiffAt_snd.prodMk contDiffAt_fst.snd)

variable [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]

private theorem Joint.int (h : Joint n K f x) (hK : IsCompact K) :
    Integrable (f x) (μ.restrict K) :=
  h.cont.integrableOn_compact hK

theorem hasFDerivAt_setIntegral_compact (hK : IsCompact K)
    (h : ∀ y ∈ K, ContDiffAt ℝ 1 (fun p : X × Y => f p.1 p.2) (x, y)) :
    HasFDerivAt (fun z => ∫ y in K, f z y ∂μ)
      (∫ y in K, fderiv ℝ (fun w => f w y) x ∂μ) x := by
  change Joint 1 K f x at h
  have he := h.evt hK (by simp)
  have hd := h.diff (m := 0) (by simp)
  obtain ⟨M, hM⟩ := hd.bound hK
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun z y => fderiv ℝ (fun w => f w y) z)
    (he.and hM) (he.mono fun _ hz => (hz.int hK).aestronglyMeasurable)
    (h.int hK) (hd.int hK).aestronglyMeasurable ?_
    (continuousOn_const (c := M) |>.integrableOn_compact hK) ?_
  · exact (ae_restrict_mem hK.measurableSet).mono fun y hy _z hz => hz.2 y hy
  · exact (ae_restrict_mem hK.measurableSet).mono fun y hy _z hz =>
      ((hz.1.flip y hy).differentiableAt one_ne_zero).hasFDerivAt

private theorem Joint.base (h : Joint 0 K f x) (hK : IsCompact K) :
    ContinuousAt (fun z => ∫ y in K, f z y ∂μ) x := by
  obtain ⟨M, hM⟩ := h.bound hK
  have hmem := ae_restrict_mem (μ := μ) hK.measurableSet
  exact continuousAt_of_dominated
    ((h.evt hK (by simp)).mono fun _ hz => (hz.int hK).aestronglyMeasurable)
    (hM.mono fun _ hz => hmem.mono hz)
    (continuousOn_const (c := M) |>.integrableOn_compact hK)
    (hmem.mono fun y hy => (h.flip y hy).continuousAt)

omit [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [OpensMeasurableSpace Y] in
private theorem commute (L : X ≃ₗᵢ[ℝ] E) (g : Y → X) :
    L (∫ y, g y ∂μ) = ∫ y, L (g y) ∂μ :=
  (L.toContinuousLinearEquiv.integral_comp_comm g).symm

private theorem Joint.ind (m : ℕ) (h : Joint m K f x) (hK : IsCompact K) :
    ContDiffAt ℝ m (fun z => ∫ y in K, f z y ∂μ) x ∧
    iteratedFDeriv ℝ m (fun z => ∫ y in K, f z y ∂μ) x =
      ∫ y in K, iteratedFDeriv ℝ m (fun z => f z y) x ∂μ := by
  induction m generalizing E with
  | zero =>
    rw [Nat.cast_zero] at *
    constructor
    · exact contDiffAt_zero.mpr ⟨_, h.evt hK (by simp),
        fun _ hz => (Joint.base hz hK).continuousWithinAt⟩
    · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact commute _ _
  | succ m ih =>
    rw [Nat.cast_succ] at *
    let g z := ∫ y in K, f z y ∂μ
    let g' z := ∫ y in K, fderiv ℝ (fun w => f w y) z ∂μ
    obtain ⟨hc, hi⟩ := ih (h.diff le_rfl)
    have he : ∀ᶠ z in 𝓝 x, HasFDerivAt g (g' z) z :=
      (h.evt hK (by simp)).mono fun z hz => hasFDerivAt_setIntegral_compact hK fun y hy =>
        (hz y hy).of_le le_add_self
    constructor
    · exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨g', ⟨_, he, fun _ hz => hz⟩, hc⟩
    · have he' : fderiv ℝ g =ᶠ[𝓝 x] g' := he.mono fun _ hz => hz.fderiv
      simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
      rw [((he'.iteratedFDeriv ℝ m).self_of_nhds).trans hi]
      exact commute (X := X [×m]→L[ℝ] X →L[ℝ] E) (E := X [×(m+1)]→L[ℝ] E) _ _

theorem iteratedFDeriv_setIntegral_compact {m : ℕ} (hK : IsCompact K)
    (h : ∀ y ∈ K, ContDiffAt ℝ m (fun p : X × Y => f p.1 p.2) (x, y)) :
    iteratedFDeriv ℝ m (fun z => ∫ y in K, f z y ∂μ) x =
      ∫ y in K, iteratedFDeriv ℝ m (fun z => f z y) x ∂μ :=
  (Joint.ind m h hK).2

theorem contDiffAt_setIntegral_compact (hK : IsCompact K)
    (h : ∀ y ∈ K, ContDiffAt ℝ n (fun p : X × Y => f p.1 p.2) (x, y)) (hn : n ≠ ω) :
    ContDiffAt ℝ n (fun z => ∫ y in K, f z y ∂μ) x := by
  cases n using WithTop.recTopCoe with
  | top => exact (hn rfl).elim
  | coe m =>
    cases m using ENat.recTopCoe with
    | coe k => exact (Joint.ind k h hK).1
    | top =>
      exact contDiffAt_infty.mpr fun k =>
        (Joint.ind k (fun y hy => contDiffAt_infty.mp (h y hy) k) hK).1

theorem hasDerivAt_setIntegral_compact {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → Y → F} {x : ℝ} (hK : IsCompact K)
    (h : ∀ y ∈ K, ContDiffAt ℝ 1 (fun p : ℝ × Y => f p.1 p.2) (x, y)) :
    HasDerivAt (fun z => ∫ y in K, f z y ∂μ)
      (∫ y in K, deriv (fun w => f w y) x ∂μ) x := by
  have H := (hasFDerivAt_setIntegral_compact (μ := μ) hK h).hasDerivAt
  rw [ContinuousLinearMap.integral_apply ((Joint.diff (m := 0) h (by simp)).int hK)] at H
  exact H

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
