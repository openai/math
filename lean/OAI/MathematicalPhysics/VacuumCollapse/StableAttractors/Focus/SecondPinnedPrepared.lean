module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondLineup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Output
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Trace

/-!
# Surgery hypothesis bundle

Common input to [V] L–N and Carve. Extends `Focus.Output` (what's
delivered by K: an approximate solution, estimates, and pinned
responses) with hypotheses on the job used to construct it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section

open Aug
variable {c : Source.Config} {j : Job c}

/-- The play `p` after focused insertion at frequency `K`. We have a
good wedge deck, defended geometry and periodic control at the base
station. Applies both to order 1 (where we have central geometry,
used for energy bounds) and to high-order carving. -/
structure Presented (v : j.Venue) (K : Scale) (p : ℋ (Play c)) : Prop
    extends Output j K p where
  deck : j.root.Deck j.D
  guard : v.Guarded
  control : j.root.Controlled
  order : j.order = 1 ∨ 8 ≤ j.order
  central : j.order = 1 → ∃ R, v.Central R

/-- Like `Presented` but also carrying a solution `q` that differs
negligibly at low orders (in slots and lab metric read at corresponding
aligned points). For use especially after correction. -/
structure Companion (v : j.Venue) (K : Scale) (p q : ℋ (Play c)) : Prop
    extends Presented v K p where
  fixed : Ev (q.toStage = j.base.toStage ∧ q.rates = j.base.rates)
  solves : Ev q.Solves
  silent : K.Negl (q.monitor j.base.toStage - p.monitor j.base.toStage)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
