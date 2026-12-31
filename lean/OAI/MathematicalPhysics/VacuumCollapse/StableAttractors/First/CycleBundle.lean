module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.EffDefs

/-!
# Bundle of macro specifications

This is a concise way to state several outputs at once. The trial prefix
(depth, count, α, J) is fixed; the `tr` argument is a Cur-indexed sequence
reinstantiating the last two trial parameters. The well threshold e depends
only on the prefix.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open Solve Cyl

/-- Canonical choice of brightness. -/
abbrev Cell.frame (c : Cell) : Frame := (c, Red.bright c)

/-- The macro family consists of exact effective solutions (`closed`: zero
residual, support and symmetry requirements); it's regular and controlled
by a compact set of stationary profiles (`cyclic`). At each choice of
parameters and time centers along the sequence it has some frozen limit
(`Twin`); this suffices to state the geometry transfer. -/
structure Bundle [cut : Cut] (tr : ℋ Trial) (w : ℋ (X 4 → Cell))
    (d : ℕ) (e : ℝ) : Prop where
  well : e ∈ Set.Ioo (0.96:ℝ) Red.lip
  cyclic : Cyclic (d^4) (fun [Cur] => @per tr) cube (fun u => (w u).frame)
  closed : Ev (Closed (d^4) (@per tr) cube (fun u => (w u).frame))
  good : Ev (∀ u ∈ cube, Good d (toPair (w u).g))
  twin {u : ℋ (X 4)} : Ev (u ∈ cube) → ∀ t : ℋ ℝ, ∃ g₀, Twin (w u) t g₀
  transfer {u : ℋ (X 4)} {g : ℋ Pair} {c : ℋ (Side → Corr)} :
    Ev (u ∈ cube) →
    Ev (Scene g c (@period tr)) →
    (∀ t g₀, Twin (w u) t g₀ → DualCmp g c t g₀) →
    Ev (∃ h m, @Visit cut tr g h m u (w u) e)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
