module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Sol
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Iterating HJ evolution to get an ancient solution

Public contract. We wish to solve the Hamilton–Jacobi equation on an unbounded time
interval. Given evolution over slabs and invariant conditions on Cauchy data,
we iterate and use compactness. See `Output` and `Iteration.iterate`.

For the ancient graph at Ai2.2, with the high-order regularity at seams for Aj2.2.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ

set_option autoImplicit false

noncomputable section
open Set Filter Topology
open scoped ContDiff

/-- Time of the `k`-th seam, with k increasing to the past. -/
def seam (T : ℝ) (k : ℕ) : ℝ := -(k * T)

theorem seam_zero (T : ℝ) : seam T 0 = 0 := by simp [seam]

theorem seam_succ (T : ℝ) (k : ℕ) : seam T (k + 1) + T = seam T k := by
  rw [seam, Nat.cast_add, add_mul, Nat.cast_one, one_mul, neg_add_rev, add_comm, ← add_assoc,
    add_neg_cancel, zero_add, seam]

theorem seam_antitone {T : ℝ} (hT : 0 ≤ T) : Antitone (seam T) := by
  intro k l h
  exact neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hT)

theorem seam_nonpos {T : ℝ} (hT : 0 ≤ T) (k : ℕ) : seam T k ≤ 0 := by
  exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg k) hT)

theorem seam_tendsto {T : ℝ} (hT : 0 < T) : Tendsto (seam T) atTop atBot := by
  exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hT)

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pair of height and momentum over the angular chart space X. -/
abbrev Fiber (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] := ℝ × (X →L[ℝ] ℝ)

/-- A scaled HJ solution `u` (height and scaled differential) with jet bounds
on a time set `I`. Spatial domain throughout is the open ball of radius 10. -/
structure Strong (τ : ℝ) (H : ℝ × X × Fiber X → ℝ) (J : ℕ)
    (R : ℝ) (u : ℝ × X → Fiber X) (I : Set ℝ) : Prop where
  sol {t} : t ∈ I → ∀ {x}, ‖x‖ < 10 → SolAt τ H u (t, x)
  cd {t} : t ∈ I → ∀ {x}, ‖x‖ < 10 → ContDiffAt ℝ J u (t, x)
  jet {t} : t ∈ I → ∀ {x}, ‖x‖ < 10 → ∀ j ≤ J, ‖iteratedFDeriv ℝ j u (t, x)‖ ≤ R
  height {t} : t ∈ I → ∀ {x}, ‖x‖ < 10 → |(u (t, x)).1| ≤ 1

/-- An ancient solution, with two additional properties:
smoothness of the spatial restriction in a cap at sufficiently deep seams;
and approximability by finite solutions starting at height 1.
We give just the pointwise inequality needed to test the region
above the graph (the pre side). -/
structure Output (τ : ℝ) (H : ℝ × X × Fiber X → ℝ) (J : ℕ) (T : ℝ)
    (cap : Set X) (R : ℝ) (u : ℝ × X → Fiber X) : Prop extends Strong τ H J R u (Iio T) where
  smooth : ∀ᶠ k in atTop, ∀ x ∈ interior cap, ContDiffAt ℝ ∞ (fun y => u (seam T k, y)) x
  approx {t} : t < T → ∀ {x}, ‖x‖ < 10 → ∀ {z}, (u (t, x)).1 < z → ∀ a : ℝ,
    ∃ b < a, b < t ∧ ∃ v, Strong τ H J R v (Ico b T) ∧
      (∀ y, ‖y‖ < 10 → (v (b, y)).1 = 1) ∧ (v (t, x)).1 < z

namespace Strong
variable {τ : ℝ} {H : ℝ × X × Fiber X → ℝ} {J : ℕ}
    {R : ℝ} {u : ℝ × X → Fiber X} {I : Set ℝ}

theorem toSol (h : Strong τ H J R u I) : Sol τ H u I where
  sol _t ht _x hx := h.sol ht hx
  cts _t ht _x hx := (h.cd ht hx).continuousAt

theorem mono (h : Strong τ H J R u I) {I' : Set ℝ} (hI : I' ⊆ I) :
    Strong τ H J R u I' where
  sol ht := h.sol (hI ht)
  cd ht := h.cd (hI ht)
  jet ht := h.jet (hI ht)
  height ht := h.height (hI ht)

theorem of_le (h : Strong τ H J R u I) {J' : ℕ} (hJ : J' ≤ J) :
    Strong τ H J' R u I where
  sol := h.sol
  cd ht _ hx := (h.cd ht hx).of_le (Nat.cast_le.mpr hJ)
  jet ht _ hx j hj := h.jet ht hx j (hj.trans hJ)
  height := h.height

end Strong

end

class Iteration : Prop where
  /-- `P k` is a condition on sections at seam k. Constant-one height with zero
  momentum satisfies it. Each admissible section at seam k+1 yields a solution
  on a time slab (including an overlap with the next slab), satisfying the
  bounds and yielding another admissible section at seam k. Further, at deep
  seams admissible sections enjoy all-order bounds on the cap. This suffices
  to run from the infinite past. -/
  iterate {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {τ : ℝ} {H : ℝ × X × Fiber X → ℝ} {J : ℕ} {T : ℝ} {cap : Set X} {R : ℝ}
    (reg : Reg τ H) (hJ : 1 ≤ J) (hT : 0 < T)
    (P : ℕ → (X → Fiber X) → Prop)
    (start : ∀ k, P k (fun _ => (1, 0)))
    (step : ∀ k s, P (k + 1) s → ∃ u,
      Strong τ H (J + 1) R u (Icc (seam T (k + 1)) (seam T (k + 1) + 2 * T)) ∧
      (∀ x, ‖x‖ < 10 → u (seam T (k + 1), x) = s x) ∧ P k (fun x => u (seam T k, x)))
    (high : ∀ᶠ k in atTop, ∀ j : ℕ, ∃ C, ∀ s, P k s → ∀ x ∈ cap,
      ContDiffAt ℝ j s x ∧ ∀ l ≤ j, ‖iteratedFDeriv ℝ l s x‖ ≤ C)
    : ∃ u, Output τ H J T cap R u

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ
