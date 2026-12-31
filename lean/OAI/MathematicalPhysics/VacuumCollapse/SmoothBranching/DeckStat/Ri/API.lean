module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Cut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.LaunchAPI

/-!
# Preparing the disk data for continuation

A fixed successful render (at one background parameter)
gives programs and estimates for continuing on the two sides.
This is Ri, up to the deterministic reading, i.e. giving paired
programs with sufficiently accurate covariance and realization, and
still with the raw data and their prices and correlations, as needed
for doing Rh.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Stat Stat.D Render
open scoped FastInstances FastInstances.Elementwise Matrix
sb_fix_matrix

local notation "N" => Freq.N

class API [Wave.Data] : Prop where
  fork [Freq] [Later] {K : Hy (Set Core)} {p : Hy ℕ} {ag δ : ℝ}
      {c : Hy Chart} {d : Hy Core} {crew : Family (Core → Backstage NoiseSlot)}
      {m : Hy (ℤ → Wave.MassSym)}
      {M : Family (Master NoiseSlot)} {h : Family (Dice → Tensor)} :
    Regime K p → GoodAg ag → GoodDelta ag δ → Ev (d ∈ K) →
    Context d → Mass.Day c d → Std 1 c.B →
    D.Scene c d m p δ (crew d) →
    Quiet K p ag δ (fun d => ((crew d).toTroupe N c).wave) M →
    Anchored d ag δ M h →
    Fork (Cyl.met d.g) (glow d) (fun ω => Cyl.met (h ω))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri
