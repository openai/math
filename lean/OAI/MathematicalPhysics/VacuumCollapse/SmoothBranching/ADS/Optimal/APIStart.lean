module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIAxis

/-!
# Long smooth evolution — starting in raw variables

Wrapper around `AxisAPI`. Start from **any** short raw solution, agreeing
on an overlap. This permits preparation by geometric local well-posedness
instead of solving constraints directly in retarded gauge. Commuting
with gauge is not necessary: the solution and its price slice are themselves
in raw variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Action CEFE Set
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

structure Passage (θ : ℝ) (k : ℕ) (u : Hy Reel) (E : Hy ℝ)
    (g : Hy Reel) (T ε x : Hy ℝ) : Prop where
  live : Ev (Live 1 T g)
  agrees : Ev (EqOn g u (iSlab (Icc 1 3)))
  tiny : TinyJets k 1 T (g - still)
  eps_pos : Ev (0 < (ε : ℝ))
  eps_tiny : ε ≺ 1
  x_big : 1 ≺ x
  fits : Ev (Fits 400 T x)
  price (w : List (Fin 4)) (hw : w.length ≤ k) (p : Hy ESU)
      (hp : Ev (p ∈ iSlab (box x))) :
    ‖Ederivs w (weyl g) p‖ ≲ ε ∧ ‖Ederivs w (conn g) p‖ ≲ ε
  duration :
    (slice x (weyl g) ^ 4 ≲ ε ^ 2 * (E + ε ^ 3)) →
      ((E : ℝ) ^ (-1 + θ) ≺ T ∧ ε ^ 3 ≺ E)

class StartAPI : Prop where
  grow {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (k : ℕ)
      {u : Hy Reel} (live : Ev (Live (1/5) 450 u))
      (near : ∀ j, TinyJets j (1/5) 450 (u - still))
      {E : Hy ℝ} (pos : Ev (0 < (E : ℝ))) (tiny : E ≺ 1) :
    ∃ (g : Hy Reel) (T ε x : Hy ℝ), Passage θ k u E g T ε x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal
