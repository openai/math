module

public import OAI.DifferentialTopology.SmoothNorm
public import OAI.DifferentialTopology.SmoothOn
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.DifferentialTopology.LinearIsomorphisms

/-!
Hadamard's integral formula and a smooth change of coordinates reducing the function near a
nondegenerate critical point to a constant quadratic form.
-/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {E F : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem SmoothAt.hasFDerivAt {f : E → F} {x : E} (h : SmoothAt f x) : HasFDerivAt f
    (differential f x) x := by
 rw [differential_eq_fderiv]
 exact (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt

open Interval
theorem contDiff_intervalIntegral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : ℝ × E → F} (h : ∀ z, SmoothAt f z)
   (n : ℕ) : ContDiff ℝ n fun x => ∫ t in (0 : ℝ)..1, f (t, x) := by
 suffices step : ∃ g : ℝ × E → E →L[ℝ] F, (∀ z, SmoothAt g z) ∧
     ∀ x, HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, f (t, y)) (∫ t in (0 : ℝ)..1, g (t, x)) x by
   obtain ⟨g, b, d⟩ := step
   cases n with
   | zero => exact_mod_cast (contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (d x).continuousAt))
   | succ n =>
     rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
     exact ⟨_, contDiff_intervalIntegral (f := g) b n, d⟩
 let g : ℝ × E → E →L[ℝ] F := fun z => differential (fun x => f (z.1,x)) z.2
 have b : ∀ z, SmoothAt g z := fun z => (h z).d_right_smoothAt
 have C := continuous_iff_continuousAt.mpr fun z => (b z).continuousAt
 refine ⟨g, b, fun x => ?_⟩
 obtain ⟨B, e⟩ := ((show IsCompact [[(0 : ℝ), 1]] from isCompact_uIcc).prod (isCompact_closedBall x 1)).exists_bound_of_continuousOn C.continuousOn

 have D (x : E) : Continuous (fun t => f (t, x)) :=
   continuous_iff_continuousAt.mpr fun t => (h (t, x)).left.continuousAt
 refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
   (F := fun x t => f (t, x)) (F' := fun x t => g (t, x)) (bound := fun _ => B)
   (closedBall_mem_nhds x zero_lt_one)
   (Eventually.of_forall fun y => (D y).aestronglyMeasurable)
   ((D x).intervalIntegrable _ _)
   (by exact (show Continuous (fun t => g (t, x)) by fun_prop).aestronglyMeasurable)
   (Eventually.of_forall fun t d y m => e _ ⟨uIoc_subset_uIcc d, m⟩)
   intervalIntegrable_const
   (Eventually.of_forall fun t _ y _ => (h (t, y)).right.hasFDerivAt)
termination_by n

theorem hadamard_lemma {f : E → F} (h : ∀ z, SmoothAt f z) :
 ∃ g : E → E →L[ℝ] F, (∀ z, SmoothAt g z) ∧ g 0 = differential f 0 ∧ ∀ z, f z = f 0 + g z z := by
 let d : ℝ × E → E →L[ℝ] F := fun p => differential f (p.1 • p.2)
 have b (p) : SmoothAt d p := (show SmoothAt (fun p : ℝ × E => p.1 • p.2) p by fun_prop).thenComp (h _).differential_smooth
 let g : E → E →L[ℝ] F := fun z => ∫ t in (0:ℝ)..1, d (t,z)
 refine ⟨g, fun _ => .of_contDiff (contDiff_infty.mpr (contDiff_intervalIntegral b)), by simp [g, d], fun z => ?_⟩
 let w := ContinuousLinearMap.apply ℝ F z
 have i : Continuous (fun t => d (t, z)) :=
   continuous_iff_continuousAt.mpr fun t => (b (t, z)).left.continuousAt
 have k (t) : HasDerivAt (fun t : ℝ => f (t • z)) (w (d (t, z))) t := by
   have a : HasDerivAt (fun t : ℝ => t • z) z t := by simpa using (hasDerivAt_id t).smul_const z
   exact (h _).hasFDerivAt.comp_hasDerivAt t a
 have y := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
   (fun t _ => k t) ((w.continuous.comp i).intervalIntegrable _ _)
 rw [w.intervalIntegral_comp_comm (i.intervalIntegrable _ _)] at y
 rw [show g z z = f z - f 0 from ?_]
 · abel
 · simpa +unfoldPartialApp [g, w] using y

theorem SmoothAt.exists_smooth_extension {f : E → F} {x : E} (a : SmoothAt f x) :
    ∃ g, (∀ y, SmoothAt g y) ∧ g =ᶠ[𝓝 x] f := by
 obtain ⟨b, r, h, k⟩ := exists_smooth_cutoff (K := {x}) isCompact_singleton (p := SmoothAt f)
    (by simpa using a.eventually)
 refine ⟨fun y => b y • f y, fun y => ?_,?_⟩
 · by_cases d : y ∈ tsupport b
   · have w := k y d
     have z := r.smoothAt y
     fun_prop
   · exact (SmoothAt.const y (0 : F)).congrOfEqOnNhd ((notMem_tsupport_iff_eventuallyEq.mp d).mono
        (by intro z hz; simp [show b z = 0 from hz]))
 · simp only [nhdsSet_singleton] at h
   exact h.mono (fun y d => by simp [d])

/-- Hadamard. -/
theorem SmoothAt.local_hadamard {f : E → F} (a : SmoothAt f 0) :
    ∃ g : E → E →L[ℝ] F, SmoothAt g 0 ∧ g 0 = differential f 0 ∧
      f =ᶠ[𝓝 0] fun x => f 0 + g x x := by
 obtain ⟨h, u, w⟩ := a.exists_smooth_extension
 obtain ⟨g, b, d, k⟩ := hadamard_lemma u
 refine ⟨g, b 0, d.trans (differential_congrNear w), w.symm.trans (EventuallyEq.of_eq (funext fun x => ?_))⟩
 exact (k x).trans (by rw [w.eq_of_nhds])

end DifferentialTopology
end
end
end OAI

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {E : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

@[reducible] def operatorTopology (G : Type)[NormedAddCommGroup G] : TopologicalSpace G := inferInstance
attribute [local instance high] operatorTopology

@[reducible] def operatorAddCommGroup (G : Type)[NormedAddCommGroup G] : AddCommMonoid G := inferInstance
attribute [local instance high] operatorAddCommGroup
@[reducible] def operatorModule (G : Type)[NormedAddCommGroup G][NormedSpace ℝ G] : Module ℝ G := inferInstance
attribute [local instance high] operatorModule

abbrev BilinearForm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
 E →L[ℝ] E →L[ℝ] ℝ

variable {f : E → ℝ}

lemma SmoothAt.quadratic_representation (a : SmoothAt f 0) (d : differential f 0 = 0) :
 ∃ B : E → BilinearForm E, SmoothAt B 0 ∧
   B 0 = (2 : ℝ)⁻¹ • differential (differential f) 0 ∧ (∀ u v : E, B 0 u v = B 0 v u) ∧
     f =ᶠ[𝓝 0] fun z => f 0 + B z z z := by
 obtain ⟨g, b, b₀, t⟩ := a.local_hadamard
 obtain ⟨B, c, _, r⟩ := b.local_hadamard
 have t' : f =ᶠ[𝓝 0] fun z => f 0 + B z z z := by
    filter_upwards [t, r] with z k p
    rw [ show f z = f 0 + g z z from k, p]
    simp [b₀, d]
 have dc (u v : E) : differential (differential f) 0 u v = B 0 u v + B 0 v u := by
    have m :
     (fun x => differential f x v) =ᶠ[𝓝 0]
         fun x => B x x v + (B x v + differential B x v x) x := by
        filter_upwards [eventually_eventuallyEq_nhds.mpr t', c.eventually] with x e s
        rw [differential_congrNear e]
        simp [differentialProc, tangentProjection_eq_id]
    have i := DFunLike.congr_fun (differential_congrNear m) u
    have := a.differential_smooth
    have := c.differential_smooth
    simpa [differentialProc, tangentProjection_split, tangentProjection_eq_id] using i
 let H : BilinearForm E := (2 : ℝ)⁻¹ • differential (differential f) 0
 refine ⟨fun x => B x + (H - B 0), by fun_prop, by dsimp; abel,?_, t'.trans (EventuallyEq.of_eq
     (funext fun x => ?_))⟩
 · intro u v
   simp [H, dc]
   ring
 · simp [H, dc]
   ring

variable (H : BilinearForm E)

/-- A small change of basis, plus an alternating correction (invisible
on diagonals when H is symmetric). -/
def inducedBilinearForm (T : E →L[ℝ] E) : BilinearForm E :=
 H + H ∘L T + (4:ℝ)⁻¹ •
  (((ContinuousLinearMap.compL ℝ E E ℝ).flip T) ∘L H ∘L T)

omit [FiniteDimensional ℝ E] in
lemma inducedBilinearForm_zero : inducedBilinearForm H 0 = H := by simp [inducedBilinearForm]

omit [FiniteDimensional ℝ E] in
lemma inducedBilinearForm_diag (s : ∀ u v, H u v = H v u) (T : E →L[ℝ] E) (x : E) :
    inducedBilinearForm H T x x = H (x + (2 : ℝ)⁻¹ • T x) (x + (2 : ℝ)⁻¹ • T x) := by
 simp [inducedBilinearForm]
 rw [s x (T x)]
 ring

lemma inducedBilinearForm_smoothAt : SmoothAt
    (inducedBilinearForm H) 0 := by unfold inducedBilinearForm; fun_prop

lemma inducedBilinearForm_diff (U : E →L[ℝ] E) : differential
    (inducedBilinearForm H) 0 U = H ∘L U := by
 unfold inducedBilinearForm
 simp [differentialProc, tangentProjection_eq_id]

lemma inducedBilinearForm_localDiffeoAt (i : H.IsInvertible) : LocalDiffeoAt
    (inducedBilinearForm H) 0 := by
 refine ⟨⟨inducedBilinearForm_smoothAt H,?_⟩,?_⟩
 · intro v _ d
   ext x
   apply i.injective
   rw [inducedBilinearForm_diff] at d
   exact (DFunLike.congr_fun d x).trans (by simp)
 · exact SurjectiveDifferential.iff_surjective_of_vectorTarget.mpr (fun U => ⟨H.inverse ∘L U,
       (inducedBilinearForm_diff H _).trans (ContinuousLinearMap.ext fun x => i.self_apply_inverse _)⟩)

lemma exists_form_normalization {B : E → BilinearForm E} (a : SmoothAt B 0) (j : B 0 = H)
   (s : ∀ u v, H u v = H v u) (i : H.IsInvertible) :
 ∃ p : E → E, LocalDiffeoAt p 0 ∧ p 0 = 0 ∧ ∀ᶠ x in 𝓝 (0:E), B x x x = H (p x) (p x) := by
 obtain ⟨u, m⟩ := (inducedBilinearForm_localDiffeoAt H i).inverseGerms
 have e : B 0 = inducedBilinearForm H 0 := j.trans (inducedBilinearForm_zero H).symm
 let t := u ∘ B
 have b : SmoothAt t 0 := a.thenComp (e.symm ▸ m.inverseSmoothAt)
 have n : t 0 = 0 := (congrArg u e).trans m.leftInverse_apply

 let p : E → E := fun x => x + (2 : ℝ)⁻¹ • t x x
 refine ⟨p,.of_iso (by unfold p; fun_prop) ?_, by simp [p],?_⟩
 · have d : differential p 0 = (1:E →L[ℝ] E) := by
     ext x
     simp [p, differentialProc, n, tangentProjection_eq_id]
   rw [d]
   exact iso_one E
 · filter_upwards [a.continuousAt.eventually (e.symm ▸ m.rightInverseNear)] with x k
   rw [← show inducedBilinearForm H (t x) = B x from k]
   exact inducedBilinearForm_diag H s _ x

lemma SmoothAt.morse_lemma (a : SmoothAt f 0) (d : differential f 0 = 0)
    (b : LocalDiffeoAt (differential f) 0) :
 ∃ (H : BilinearForm E) (p : E → E), H.IsInvertible ∧ (∀ u v, H u v = H v u) ∧
   LocalDiffeoAt p 0 ∧ p 0 = 0 ∧ f =ᶠ[𝓝 (0:E)] fun x => f 0 + H (p x) (p x) := by
 obtain ⟨B, s, e, y, h⟩ := a.quadratic_representation d
 have i : (B 0).IsInvertible := by
   rw [e]
   refine make_iso
      ⟨(smul_right_injective (E →L[ℝ] ℝ) (show (2:ℝ)⁻¹ ≠ 0 by norm_num)).comp b.iso.injective,?_⟩
   intro v
   obtain ⟨u, f⟩ := b.iso.surjective ((2 : ℝ) • v)
   exact ⟨u, by rw [smul_apply, f]; simp⟩
 obtain ⟨p, c, m, g⟩ := exists_form_normalization (B 0) s rfl y i
 exact ⟨_, p, i, y, c, m, h.trans (g.mono fun x r => congrArg (f 0 + ·) r)⟩

end DifferentialTopology

end

end

end OAI
