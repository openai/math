module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import Mathlib.Analysis.Calculus.MeanValue -- internal
import Mathlib.Analysis.Calculus.ContDiff.Bounds

-- internal

/-!
# Bounded jets

Periodic nonlinearities, possibly with base dependence. We will
estimate nonlinear field operations in terms of jet bounds on balls
in the fibers; see `Stair`, `Fields` and `Rem`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

public section
noncomputable section

open Set
variable {d k j : ℕ} {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Finite-order bounds on a nonlinearity, on a fiber ball.
Global regularity, local bounds. -/
structure FiberBd (m : ℕ) (f : X d × E → F) (radius size : ℝ) : Prop where
  per (y : E) : Per (fun x => f (x, y))
  reg : ContDiff ℝ m f
  bound (k : ℕ) (hk : k ≤ m) (z : X d × E) (hz : ‖z.2‖ ≤ radius) :
    ‖iteratedFDeriv ℝ k f z‖ ≤ size

variable {f : X d × E → F} {R L : ℝ}

namespace FiberBd

theorem val (h : FiberBd k f R L) (z : X d × E) (hz : ‖z.2‖ ≤ R) : ‖f z‖ ≤ L := /-impl-/ by
  simpa using h.bound 0 (Nat.zero_le _) z hz

theorem lower (h : FiberBd k f R L) (hj : j ≤ k) : FiberBd j f R L := /-impl-/
  ⟨h.per, h.reg.of_le (by exact_mod_cast hj), fun i hi => h.bound i (hi.trans hj)⟩

theorem mono (h : FiberBd k f R L) {L' : ℝ} (hL : L ≤ L') : FiberBd k f R L' := /-impl-/
  ⟨h.per, h.reg, fun _ hj _ hz => (h.bound _ hj _ hz).trans hL⟩

theorem small (h : FiberBd k f R L) {R' : ℝ} (hR : R' ≤ R) : FiberBd k f R' L := /-impl-/
  ⟨h.per, h.reg, fun _ hj _ hz => h.bound _ hj _ (hz.trans hR)⟩

theorem nn (h : FiberBd k f R L) (hR : 0 ≤ R) : 0 ≤ L := /-impl-/
  (norm_nonneg _).trans (h.val 0 (by simpa))

theorem map (h : FiberBd k f R L) (M : F →L[ℝ] G) :
    FiberBd k (M ∘ f) R (‖M‖ * L) := /-impl-/
  ⟨fun y x z => congrArg M (h.per y x z), M.contDiff.comp h.reg, fun j hj z hz =>
    (M.norm_iteratedFDeriv_comp_left h.reg.contDiffAt (by exact_mod_cast hj)).trans
      (mul_le_mul_of_nonneg_left (h.bound j hj z hz) (norm_nonneg _))⟩

theorem pre (h : FiberBd k f R L) (P : G →L[ℝ] E) (hP : ∀ y, ‖P y‖ ≤ ‖y‖) :
    FiberBd k (fun z : X d × G => f (z.1, P z.2)) R L := /-impl-/ by
  let M := (ContinuousLinearMap.id ℝ (X d)).prodMap P
  have hM : ‖M‖ ≤ 1 := by
    refine M.opNorm_le_bound zero_le_one (fun z => ?_)
    rw [one_mul]; exact max_le_max le_rfl (hP _)
  change FiberBd k (f ∘ M) R L
  refine ⟨fun y => h.per (P y), h.reg.comp M.contDiff, fun j hj z hz => ?_⟩
  rw [M.iteratedFDeriv_comp_right h.reg z (by exact_mod_cast hj)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
  refine le_trans ?_ (h.bound j hj (M z) ((hP _).trans hz))
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hM)

theorem lip_jet (h : FiberBd k f R L) (hj : j < k) (x : X d)
    {y z : E} (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖iteratedFDeriv ℝ j f (x, y) - iteratedFDeriv ℝ j f (x, z)‖ ≤ L * ‖y-z‖ := /-impl-/ by
  have hd := h.reg.differentiable_iteratedFDeriv (m := j) (by exact_mod_cast hj)
  have C := (convex_univ (𝕜 := ℝ) (E := X d)).prod (convex_closedBall (0 : E) R)
  simpa [Prod.norm_def] using C.norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => hd _)
    (fun p hp => by
      rw [norm_fderiv_iteratedFDeriv]; exact h.bound _ hj p (by simpa using hp.2))
    (x := (x, z)) (y := (x, y)) (by simpa using hz) (by simpa using hy)

theorem lip (h : FiberBd k f R L) (hk : 1 ≤ k) (x : X d)
    {y z : E} (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖f (x, y) - f (x, z)‖ ≤ L * ‖y-z‖ := /-impl-/ by
  refine le_trans ?_ (h.lip_jet (j := 0) hk x hy hz)
  simpa using (ContinuousMultilinearMap.le_opNorm
    (iteratedFDeriv ℝ 0 f (x, y) - iteratedFDeriv ℝ 0 f (x, z)) 0)

end FiberBd

theorem per_jet (hp : ∀ y, Per (fun x => f (x, y))) (y : E) (k : ℕ) :
    Per fun x => iteratedFDeriv ℝ k f (x, y) := /-impl-/ by
  intro x z
  have e : (fun p => f (p+(step z, 0))) = f := by
    ext ⟨x, y⟩
    simpa using hp y x z
  beta_reduce
  rw [show (x + step z, y) = (x, y)+(step z, 0) by simp,
    ← iteratedFDeriv_comp_add_right, e]

theorem exists_fiberBd [FiniteDimensional ℝ E]
    (hp : ∀ y, Per (fun x => f (x, y))) (hf : ContDiff ℝ k f) (R : ℝ) :
    ∃ L > 0, FiberBd k f R L := /-impl-/ by
  let := FiniteDimensional.proper_real E
  have K := (isCompact_closedBall (0:X d) Real.pi).prod (isCompact_closedBall (0:E) R)
  choose C hC using fun i : Fin (k+1) => K.exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := i)
      (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt)).continuousOn
  obtain ⟨L, hL⟩ := (finite_range C).bddAbove
  refine ⟨max L 1, by positivity, hp, hf, fun j hj => ?_⟩
  rintro ⟨x, y⟩ hy
  refine Per.of_cube ((per_jet hp y j).comp (fun z => ‖z‖ ≤ max L 1)) (fun x hx => ?_) x
  exact le_max_of_le_left ((hC ⟨j, by omega⟩ _ ⟨cube_subset_ball d hx, by simpa⟩).trans
    (hL (mem_range_self _)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
