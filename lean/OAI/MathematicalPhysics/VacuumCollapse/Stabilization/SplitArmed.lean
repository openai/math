module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase

/-!
# Room to split the center

The open injectivity condition on the symmetric square of an auxiliary plane.
We formulate it without symmetric powers, using linear independence.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

set_option autoImplicit false
noncomputable section
open SmoothBranching

/-- Indexing pairs in a symmetric square. -/
abbrev pairs (k : ℕ) := {p : Fin k × Fin k // p.1 ≤ p.2}

/-- Room needed in the auxiliary plane to prescribe a center of dimension `d`. -/
def width (d : ℕ) := 4 * d ^ 2

/-- Injective on Sym² of some k-plane, for symmetric Q. -/
def Armed (k : ℕ) {n : ℕ} (Q : V n →L[ℝ] V n →L[ℝ] V n) : Prop :=
  ∃ u : Fin k → V n,
    LinearIndependent ℝ (fun p : pairs k => Q (u p.1.1) (u p.1.2))

variable {k n : ℕ} {Q Q' : V n →L[ℝ] V n →L[ℝ] V n}

theorem Armed.transfer (h : Armed k Q) (f : V n → V n) (L : V n →ₗ[ℝ] V n)
    (hL : Function.Injective L)
    (he : ∀ x y, Q' (f x) (f y) = L (Q x y)) :
    Armed k Q' := by
  obtain ⟨u, hu⟩ := h
  refine ⟨fun j => f (u j), ?_⟩
  simp_rw [he]
  exact hu.map' L (LinearMap.ker_eq_bot.mpr hL)

theorem Armed.smul (h : Armed k Q) {c : ℝ} (hc : c ≠ 0) : Armed k (c • Q) :=
  h.transfer id (c • LinearMap.id)
    (by exact smul_right_injective _ hc) (by intros; rfl)

theorem isOpen_armed : IsOpen { Q | Armed k (n := n) Q } := by
  rw [isOpen_iff_mem_nhds]
  rintro Q ⟨u, hu⟩
  have h : ContinuousAt (fun R : V n →L[ℝ] V n →L[ℝ] V n =>
      fun p : pairs k => R (u p.1.1) (u p.1.2)) Q := by fun_prop
  exact (h.eventually hu.eventually).mono fun _ hR => ⟨u, hR⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
