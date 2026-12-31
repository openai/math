module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Dependence of higher partial derivatives on both variables
-/

namespace OAI.Analysis.Calculus.JointSpatial

public section

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {m n : WithTop ℕ∞}

/-- Differentiate k times in F and keep m orders of joint regularity. -/
theorem contDiffAt_iteratedFDeriv_snd {f : E × F → G} {x : E × F}
    (hf : ContDiffAt 𝕜 n f x) {k : ℕ} (hk : m + k ≤ n) :
    ContDiffAt 𝕜 m (fun z : E × F =>
      iteratedFDeriv 𝕜 k (fun y => f (z.1, y)) z.2) x := by
  induction k generalizing m with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hk
    exact (continuousMultilinearCurryFin0 𝕜 F G).symm.contDiff.contDiffAt.comp x
      (hf.of_le hk)
  | succ k ih =>
    let g := fun (z : E × F) (r : F) => iteratedFDeriv 𝕜 k (fun y => f (z.1, y)) r
    have high : ContDiffAt 𝕜 (m + 1) (Function.uncurry g) (x, x.2) :=
      .comp (x, x.2) (ih (by simpa [Nat.cast_succ, add_right_comm, ← add_assoc] using hk))
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have h := high.fderiv (g := Prod.snd) (contDiffAt_snd (n := m)) le_rfl
    simp_rw [iteratedFDeriv_succ_eq_comp_left]
    exact (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (k + 1) => F) G).symm.contDiff
      |>.contDiffAt.comp x h

theorem iteratedDerivWithin_clm_comp (A : E →L[𝕜] F) {f : 𝕜 → E} {s : Set 𝕜} {t : 𝕜}
    (hf : ContDiffWithinAt 𝕜 n f s t) (hs : UniqueDiffOn 𝕜 s) (ht : t ∈ s)
    {j : ℕ} (hj : j ≤ n) :
    iteratedDerivWithin j (A ∘ f) s t = A (iteratedDerivWithin j f s t) := by
  unfold iteratedDerivWithin
  rw [A.iteratedFDerivWithin_comp_left hf hs ht hj]
  rfl

end

end OAI.Analysis.Calculus.JointSpatial
