module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierVolume
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fold -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriodize -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Normalized measure of periodic functions

Continues `Volume`. Periodic functions in Lᵖ on the torus are locally in
Lᵖ on the covering space, and the integral of a periodic function is
translation invariant (both proofs via `Periodize`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory Filter
open scoped Real

variable {d : ℕ}

theorem exists_per {E : Type*} (f : X d → E) :
    ∃ g, Per g ∧ Set.EqOn g f (cube d) := /-impl-/
  ⟨fun x => f (Fold.rep x), Fold.per_rep.comp _, fun _ hx => congrArg f (Fold.rep_of_mem hx)⟩

variable {E : Type*} [NormedAddCommGroup E] {f : X d → E} {p : ENNReal}

private theorem memLp_roll_local {s t : Set (X d)} (hs : Bornology.IsBounded s)
    (hf : Function.support f ⊆ s) (hi : MemLp f p volume) (ht : Bornology.IsBounded t) :
    MemLp (roll f) p (volume.restrict t) := /-impl-/ by
  apply MemLp.mono_measure (Measure.restrict_mono subset_closure le_rfl)
  obtain ⟨u, hu⟩ := roll_local_finset (E := E) hs ht.closure
  have h (k) : MemLp (fun x => f (x + step k)) p volume :=
    hi.comp_measurePreserving (measurePreserving_add_right ..)
  exact ((memLp_finsetSum u (fun k _ => h k)).restrict _).ae_eq
    ((ae_restrict_mem isClosed_closure.measurableSet).mono (fun x hx => (hu hf x hx).symm))

theorem memLp_roll {s : Set (X d)} (hs : Bornology.IsBounded s)
    (hf : Function.support f ⊆ s) (hi : MemLp f p volume) : MemLp (roll f) p (μ d) :=
  memLp_μ_iff.mpr (memLp_roll_local hs hf hi (isBounded_cube d))

private theorem on_cube (hi : MemLp f p (μ d)) : MemLp ((cube d).indicator f) p volume :=
  (memLp_indicator_iff_restrict (measurableSet_cube d)).mpr (memLp_μ_iff.mp hi)

namespace Per

theorem memLp_restrict (hf : Per f) (hi : MemLp f p (μ d))
    {s : Set (X d)} (hs : Bornology.IsBounded s) :
    MemLp f p (volume.restrict s) := /-impl-/ by
  rw [← roll_indicator_cube hf]
  exact memLp_roll_local (isBounded_cube d) (Set.support_indicator_subset ..) (on_cube hi) hs

theorem locallyIntegrable (hf : Per f) (hi : Integrable f (μ d)) : LocallyIntegrable f := by
  intro x
  exact ⟨_, Metric.ball_mem_nhds x one_pos, memLp_one_iff_integrable.mp
    (hf.memLp_restrict (memLp_one_iff_integrable.mpr hi) Metric.isBounded_ball)⟩

theorem memLp_add (hf : Per f) (hi : MemLp f p (μ d)) (a : X d) :
    MemLp (fun x => f (x+a)) p (μ d) := /-impl-/ by
  rw [← roll_indicator_cube hf, ← roll_translate]
  refine memLp_roll (s := Metric.closedBall (-a) π) Metric.isBounded_closedBall (fun x hx => ?_)
    ((on_cube hi).comp_measurePreserving (measurePreserving_add_right ..))
  rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
  exact norm_le_of_mem_cube (Set.support_indicator_subset hx)

theorem integrable_add (hf : Per f) (hi : Integrable f (μ d)) (a : X d) :
    Integrable (fun x => f (x+a)) (μ d) := by
  rw [← memLp_one_iff_integrable] at hi ⊢
  exact hf.memLp_add hi a

theorem integral_add [NormedSpace ℝ E] (hf : Per f) (a : X d) :
    ∫ x, f (x+a) ∂μ d = ∫ x, f x ∂μ d := /-impl-/ by
  by_cases hi : Integrable f (μ d)
  · have hg := memLp_one_iff_integrable.mp (on_cube (memLp_one_iff_integrable.mpr hi))
    rw [← roll_indicator_cube hf, ← roll_translate, integral_roll (hg.comp_add_right a),
      integral_roll hg, integral_add_right_eq_self]
  · have he : ¬ Integrable (fun x => f (x+a)) (μ d) := by
      intro h
      exact hi (by simpa using (hf.translate a).integrable_add h (-a))
    rw [integral_undef he, integral_undef hi]

theorem mass_add {r : ℝ} (hf : Per f) (hi : Mass (μ d) f r) (a : X d) :
    Mass (μ d) (fun x => f (x+a)) r :=
  ⟨hf.integrable_add hi.int a, (hf.norm.integral_add a).trans_le hi.bound⟩

end Per

theorem null_frontier_cube (d : ℕ) : volume (frontier (cube d)) = 0 := by
  rw [frontier, closure_cube, interior_cube, Metric.closedBall_sdiff_ball]
  exact volume.addHaar_sphere_of_ne_zero _ Real.pi_pos.ne'

theorem cube_ae_ball (d : ℕ) : cube d =ᵐ[volume] Metric.ball 0 π := by
  rw [← interior_cube]
  exact (interior_ae_eq_of_null_frontier (null_frontier_cube d)).symm

theorem cube_ae_closedBall (d : ℕ) : cube d =ᵐ[volume] Metric.closedBall 0 π := by
  rw [← closure_cube]
  exact (closure_ae_eq_of_null_frontier (null_frontier_cube d)).symm

theorem measurePreserving_neg_μ (d : ℕ) : MeasurePreserving (fun x => -x) (μ d) (μ d) := by
  let s := Metric.ball (0 : X d) π
  have he : (-·) ⁻¹' s = s := by ext; simp [s]
  rw [μ, Measure.restrict_congr_set (cube_ae_ball d)]
  apply MeasurePreserving.smul_measure
  simpa only [he] using (volume : Measure (X d)).measurePreserving_neg.restrict_preimage
    (show MeasurableSet s from measurableSet_ball)

theorem integral_neg_μ [NormedSpace ℝ E] (f : X d → E) :
    ∫ x, f (-x) ∂μ d = ∫ x, f x ∂μ d :=
  (measurePreserving_neg_μ d).integral_comp
    (Homeomorph.neg (X d)).measurableEmbedding f

theorem Per.eq_of_ae {g : X d → E} (hf : Per f) (hg : Per g)
    (hfc : Continuous f) (hgc : Continuous g) (h : f =ᵐ[μ d] g) : f = g :=
  (hfc.ae_eq_iff_eq volume hgc).mp ((hf.map₂ hg Eq).ae_iff.mp h)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
