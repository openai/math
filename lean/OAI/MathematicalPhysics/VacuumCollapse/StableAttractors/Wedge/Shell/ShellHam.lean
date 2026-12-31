module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ShellData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Hamilton

-- internal

/-!
# Comoving Hamiltonian estimates

All tests with respect to a shell T.
For l=0,1 (the estimates here), under T.Ok,
`Pass l g` can be supplied by `Input l g g₀` with regular witness g₀,
and similarly `Compare` by `Pair`. See ShellAPI.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell

set_option autoImplicit false
open scoped Accelerate

public section

noncomputable section

open Cyl

variable {n : ℕ} {T : Shell n} (hT : T.Ok) {ξ : ℋ (X 3)} (hξ : T.Momentum ξ)
variable {g h : ℋ (X n → GField)} {s : ℋ ℝ}

theorem Pass.temporal {l : ℕ} (hg : T.Pass l g) :
    Ev (Temporal (pullMetric T.map (g T.p) T.x)) := /-impl-/ by
  evt [hg.tame.temporal] with h
  exact (chart_com (k := ⊤) _ _ _ _).temporal h.self_of_nhds

include hT hξ

/-- Hamiltonian symbol bound with small depth gain. -/
theorem Pass.ham (hg : T.Pass 0 g) : T.PhaseSym ξ (T.ham g) T.gain := /-impl-/
  (hg.check.ham hT hξ).single false

/-- Hamiltonian vector field with same small depth gain.
Uses one more spatial derivative. -/
theorem Pass.rhs (hg : T.Pass 1 g) : T.PhaseSym ξ (T.rhs g) T.gain := /-impl-/
  (hg.check.rhs hT hξ).1.single false

/-- Larger gain for the angular velocity. -/
theorem Pass.angular (hg : T.Pass 1 g) :
    T.PhaseSym ξ (fun p z => X.tail (T.rhs g p z).1) (T.d ^ (0.9 : ℝ)) := /-impl-/
  (hg.check.rhs hT hξ).2.single false

theorem Compare.ham (hg : T.Compare 0 g h s) :
    T.PhaseSym ξ (T.ham g - T.ham h) (s * T.gain) := /-impl-/
  (hg.check.ham hT hξ).diff

theorem Compare.rhs (hg : T.Compare 1 g h s) :
    T.PhaseSym ξ (T.rhs g - T.rhs h) (s * T.gain) := /-impl-/
  (hg.check.rhs hT hξ).1.diff

theorem Compare.angular (hg : T.Compare 1 g h s) :
    T.PhaseSym ξ (fun p z => X.tail ((T.rhs g p z) - (T.rhs h p z)).1)
      (s * T.d ^ (0.9 : ℝ)) := /-impl-/
  (hg.check.rhs hT hξ).2.diff

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell
