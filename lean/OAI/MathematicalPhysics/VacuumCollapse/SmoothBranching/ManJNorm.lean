module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Pointwise jet norms

`jnorm k f x` and `jnormWithin k f s x` are the supremum, over orders up to k,
of the norms of iterated derivatives at x, respectively absolutely or within s.

As with the iterated derivatives, use in contexts with corresponding C^k regularity
(and with `x ∈ s`, `UniqueDiffOn ℝ s` in the Within case).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Filter Topology Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def jnormWithin (k : ℕ) (f : E → F) (s : Set E) (x : E) : ℝ :=
  (Finset.Iic k).sup' Finset.nonempty_Iic (fun i => ‖iteratedFDerivWithin ℝ i f s x‖)

def jnorm (k : ℕ) (f : E → F) (x : E) : ℝ := jnormWithin k f univ x

variable {j k : ℕ} {f g : E → F} {x : E} {s t : Set E} {r : ℝ}

theorem jnormWithin_univ : jnormWithin k f univ = jnorm k f := rfl

theorem jnormWithin_le_iff :
    jnormWithin k f s x ≤ r ↔ ∀ i ≤ k, ‖iteratedFDerivWithin ℝ i f s x‖ ≤ r := by
  simp only [jnormWithin, Finset.sup'_le_iff, Finset.mem_Iic]

theorem jnorm_le_iff :
    jnorm k f x ≤ r ↔ ∀ i ≤ k, ‖iteratedFDeriv ℝ i f x‖ ≤ r := by
  simp only [jnorm, jnormWithin_le_iff, iteratedFDerivWithin_univ]

theorem iteratedFDerivWithin_le_jnormWithin (h : j ≤ k) :
    ‖iteratedFDerivWithin ℝ j f s x‖ ≤ jnormWithin k f s x :=
  jnormWithin_le_iff.mp le_rfl _ h

theorem iteratedFDeriv_le_jnorm (h : j ≤ k) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ jnorm k f x :=
  jnorm_le_iff.mp le_rfl _ h

theorem jnormWithin_zero : jnormWithin 0 f s x = ‖f x‖ := by
  apply eq_of_forall_ge_iff
  intro r
  simp only [jnormWithin_le_iff, Nat.le_zero, forall_eq, norm_iteratedFDerivWithin_zero]

theorem jnorm_zero : jnorm 0 f x = ‖f x‖ :=
  jnormWithin_zero

theorem jnormWithin_mono (h : j ≤ k) : jnormWithin j f s x ≤ jnormWithin k f s x :=
  jnormWithin_le_iff.mpr fun _ hi => iteratedFDerivWithin_le_jnormWithin (hi.trans h)

theorem jnorm_mono (h : j ≤ k) : jnorm j f x ≤ jnorm k f x :=
  jnormWithin_mono h

theorem norm_le_jnormWithin (k : ℕ) (f : E → F) (s : Set E) (x : E) :
    ‖f x‖ ≤ jnormWithin k f s x :=
  jnormWithin_zero.ge.trans (jnormWithin_mono k.zero_le)

theorem norm_le_jnorm (k : ℕ) (f : E → F) (x : E) :
    ‖f x‖ ≤ jnorm k f x :=
  norm_le_jnormWithin k f _ x

theorem jnormWithin_nonneg (k : ℕ) (f : E → F) (s : Set E) (x : E) :
    0 ≤ jnormWithin k f s x :=
  (norm_nonneg _).trans (norm_le_jnormWithin k f s x)

theorem jnorm_nonneg (k : ℕ) (f : E → F) (x : E) :
    0 ≤ jnorm k f x :=
  jnormWithin_nonneg k f _ x

theorem jnormWithin_succ :
    jnormWithin (k + 1) f s x = max (jnormWithin k f s x)
      ‖iteratedFDerivWithin ℝ (k + 1) f s x‖ := by
  apply eq_of_forall_ge_iff
  intro r
  rw [max_le_iff, jnormWithin_le_iff, jnormWithin_le_iff]
  constructor
  · exact fun h => ⟨fun _ hi => h _ (Nat.le_succ_of_le hi), h _ le_rfl⟩
  · rintro ⟨h, hk⟩ i hi
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · exact h i (Nat.le_of_lt_succ hi)
    · exact hk

theorem jnorm_succ :
    jnorm (k + 1) f x = max (jnorm k f x) ‖iteratedFDeriv ℝ (k + 1) f x‖ := by
  rw [jnorm, jnormWithin_succ, jnormWithin_univ, iteratedFDerivWithin_univ]

theorem jnormWithin_succ' (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    jnormWithin (k + 1) f s x = max ‖f x‖ (jnormWithin k (fderivWithin ℝ f s) s x) := by
  apply eq_of_forall_ge_iff
  intro r
  simp only [max_le_iff, jnormWithin_le_iff,
    norm_iteratedFDerivWithin_fderivWithin hs hx]
  constructor
  · intro h
    exact ⟨by simpa only [norm_iteratedFDerivWithin_zero] using h 0 (Nat.zero_le _),
      fun _ hi => h _ (Nat.succ_le_succ hi)⟩
  · rintro ⟨hz, h⟩ (_|i) hi
    · exact (norm_iteratedFDerivWithin_zero).le.trans hz
    · exact h i (Nat.le_of_succ_le_succ hi)

theorem jnorm_succ' :
    jnorm (k + 1) f x = max ‖f x‖ (jnorm k (fderiv ℝ f) x) := by
  rw [jnorm, jnormWithin_succ' uniqueDiffOn_univ (mem_univ _),
    jnormWithin_univ, fderivWithin_univ]

theorem jnormWithin_fderivWithin_le (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    jnormWithin k (fderivWithin ℝ f s) s x ≤ jnormWithin (k + 1) f s x :=
  (le_max_right _ _).trans (jnormWithin_succ' hs hx).ge

theorem jnorm_fderiv_le :
    jnorm k (fderiv ℝ f) x ≤ jnorm (k + 1) f x :=
  (le_max_right _ _).trans jnorm_succ'.ge

theorem fderivWithin_le_jnormWithin (hk : 1 ≤ k) (hs : UniqueDiffWithinAt ℝ s x) :
    ‖fderivWithin ℝ f s x‖ ≤ jnormWithin k f s x :=
  (norm_iteratedFDerivWithin_one f hs).ge.trans (iteratedFDerivWithin_le_jnormWithin hk)

theorem fderiv_le_jnorm (hk : 1 ≤ k) :
    ‖fderiv ℝ f x‖ ≤ jnorm k f x :=
  (norm_iteratedFDeriv_one f).ge.trans (iteratedFDeriv_le_jnorm hk)

theorem jnormWithin_congr_set (h : s =ᶠ[𝓝 x] t) :
    jnormWithin k f s x = jnormWithin k f t x := by
  simp only [jnormWithin, iteratedFDerivWithin_congr_set h]

theorem jnormWithin_of_mem_nhds (h : s ∈ 𝓝 x) :
    jnormWithin k f s x = jnorm k f x :=
  jnormWithin_congr_set (eventuallyEqSet_univ.mpr h)

theorem jnormWithin_congr (h : f =ᶠ[𝓝[s] x] g) (hx : x ∈ s) :
    jnormWithin k f s x = jnormWithin k g s x := by
  simp only [jnormWithin, h.iteratedFDerivWithin_eq (h.eq_of_nhdsWithin hx)]

theorem jnorm_congr (h : f =ᶠ[𝓝 x] g) :
    jnorm k f x = jnorm k g x :=
  jnormWithin_congr (h.filter_mono nhdsWithin_le_nhds) (mem_univ _)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
