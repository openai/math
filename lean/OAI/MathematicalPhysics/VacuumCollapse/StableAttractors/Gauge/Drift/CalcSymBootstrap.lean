module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

/-!
# Bootstrapping derivative prices
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift

set_option autoImplicit false

open Filter Topology

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Axes E ι] [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Gauge} {x : ℋ E} {f : ℋ (E → F)} {k : ℕ∞} {c : ℋ (ι → ℝ)} {s : ℋ ℝ}

/-- Bootstrap all derivative bounds. Differentiability suffices since
regularity at the next stage follows too. -/
theorem bootstrap
    (hd : Ev (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y))
    (step : ∀ n : ℕ, n < k → P.Drift n f x c s → ∀ i, P.Sym n (StableAttractors.pd i f) x c (s * c i)) :
    P.Drift k f x c s := by
  refine .of_fin fun n hn => ?_
  induction n with
  | zero =>
    refine .build0 (.of_ev ?_)
    evt [hd]
    exact contDiffAt_zero.mpr ⟨_, hd, fun _ h => h.continuousAt.continuousWithinAt⟩
  | succ n ih =>
    have hnk : (n : ℕ∞) < k := (Nat.cast_lt.mpr n.lt_succ_self).trans_le hn
    have h := step n hnk (ih hnk.le)
    rw [Nat.cast_succ]
    refine .of_pd_succ (.of_ev ?_) h
    evt [hd, eventually_all.mpr (fun i => (h i).uc n le_rfl)] with hd h
    exact CAt.succ_of_pd hd h

theorem bootstrap_deriv {f g : ℋ (ℝ → F)} {t : ℋ ℝ} {c : ℋ (Unit → ℝ)}
    (hd : Ev (∀ᶠ y in 𝓝 t, HasDerivAt f (g y) y))
    (step : ∀ n : ℕ, n < k → P.Drift n f t c s → P.Sym n g t c (s * c ())) :
    P.Drift k f t c s := by
  refine .bootstrap (hd.mono fun h => h.mono fun _ h => h.differentiableAt) fun n hn h _ =>
    (step n hn h).congr ?_
  exact hd.mono fun h => h.mono fun _ h => h.deriv

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift
