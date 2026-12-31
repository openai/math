module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierVolume -- internal
import Mathlib.MeasureTheory.Group.Integral

-- internal

/-!
# Periodization by translates

`roll` pushes functions down to the torus by summing over all translates.
For L¹ data in a Banach space this can be pathological on a null set,
but gives L¹ output and intertwines integrals up to normalization.
See also `Haar` for more on periodic functions (e.g. translation
invariance of the integral) and `Roll` for regularity.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory

variable {d : ℕ}

variable {E : Type*} [NormedAddCommGroup E]
  {f : X d → E} {s : Set (X d)}

theorem per_roll (f : X d → E) : Per (roll f) := by
  intro x k
  rw [roll, roll]
  symm
  rw [← (Equiv.addLeft k).tsum_eq]
  simp [step_add, add_assoc]

theorem support_roll (f : X d → E) :
    Function.support (roll f) ⊆ orbit (Function.support f) := by
  intro x hx
  by_contra hn
  have hz k : f (x + step k) = 0 := by_contra fun h => hn ⟨k, h⟩
  exact hx (by simp [roll, hz])

theorem tsupport_roll (hf : HasCompactSupport f) :
    tsupport (roll f) ⊆ orbit (tsupport f) :=
  closure_minimal ((support_roll f).trans (orbit_mono subset_closure)) (isClosed_orbit hf)

theorem roll_eqOn_cube (hf : Function.support f ⊆ cube d) :
    Set.EqOn (roll f) f (cube d) := by
  intro x hx
  rw [roll, tsum_eq_single 0, step_zero, add_zero]
  exact fun k hk => by_contra fun h => hk (eq_zero_of_step_mem_cube hx (hf h))

theorem roll_indicator_cube (hf : Per f) : roll ((cube d).indicator f) = f := by
  funext x
  obtain ⟨k, hk⟩ := (existsUnique_cube x).exists
  rw [← per_roll _ x k, roll_eqOn_cube _ hk, Set.indicator_of_mem hk, hf]
  exact Set.support_indicator_subset ..

theorem roll_translate (f : X d → E) (a : X d) :
    roll (fun x => f (x+a)) = fun x => roll f (x+a) := by
  funext x
  unfold roll; simp only [add_right_comm x a]

theorem roll_reflect (f : X d → E) :
    roll (fun x => f (-x)) = fun x => roll f (-x) := by
  funext x
  unfold roll
  rw [← (Equiv.neg _).tsum_eq]
  simp only [Equiv.neg_apply, step_neg, neg_add, neg_neg]

theorem roll_nonneg {f : X d → ℝ} (hf : ∀ x, 0 ≤ f x) (x : X d) : 0 ≤ roll f x :=
  tsum_nonneg fun _ => hf _

theorem finite_roll (hf : HasCompactSupport f) (x : X d) :
    {k | f (x + step k) ≠ 0}.Finite :=
  (finite_steps (Bornology.isBounded_singleton (x := x))
    hf.isBounded).subset fun _ h => ⟨x, rfl, subset_closure h⟩

theorem roll_local_finset (hs : Bornology.IsBounded s) {t : Set (X d)} (ht : Bornology.IsBounded t) :
    ∃ F : Finset (Z d), ∀ {f : X d → E}, Function.support f ⊆ s →
      ∀ x ∈ t, roll f x = ∑ k ∈ F, f (x + step k) := by
  refine ⟨(finite_steps ht hs).toFinset, fun {f} hf x hx =>
    tsum_eq_sum fun k hk => by_contra fun h => hk ?_⟩
  exact (Set.Finite.mem_toFinset _).mpr ⟨x, hx, hf h⟩

theorem massSeries_roll {r : ℝ} (h : Mass volume f r) :
    MassSeries (μ d) (fun k x => f (x + step k)) (cvol d * r) := /-impl-/ by
  refine ⟨fun k => integrable_μ_iff.mpr (h.int.comp_add_right _).integrableOn, ?_⟩
  refine SumBd.of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun t => ?_)
  have hs := hasSum_unfold h.int.norm
  apply le_trans (hs.summable.sum_le_tsum t (fun _ _ =>
    integral_nonneg fun _ => norm_nonneg _))
  rw [hs.tsum_eq]; exact mul_le_mul_of_nonneg_left h.bound (cvol_nonneg d)

theorem mass_roll [CompleteSpace E] {r : ℝ} (h : Mass volume f r) :
    Mass (μ d) (roll f) (cvol d * r) :=
  (massSeries_roll h).tsum

theorem integrable_roll [CompleteSpace E] (hf : Integrable f) :
    Integrable (roll f) (μ d) :=
  (mass_roll (Mass.of_integrable hf)).int

theorem integral_roll [NormedSpace ℝ E] (hf : Integrable f) :
    ∫ x, roll f x ∂μ d = cvol d • ∫ x, f x := /-impl-/
  (massSeries_roll (Mass.of_integrable hf)).interchange.trans (hasSum_unfold hf).tsum_eq

theorem Per.mul_roll {g : X d → ℂ} (hg : Per g) (f : X d → ℂ) :
    roll (fun x => g x * f x) = fun x => g x * roll f x := by
  funext x; simp [roll, hg _, tsum_mul_left]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
