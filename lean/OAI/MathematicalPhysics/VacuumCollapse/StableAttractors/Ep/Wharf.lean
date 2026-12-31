module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutWharf
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Admiralty.ThirdRibbonMatchGeography -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Coverage of the matching box by one tape

For use in the tape estimates. Interface to `Geography`
with just the coverage result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Wharf

set_option autoImplicit false

open scoped Tactic.Generic

open Ribbon

/-- Each point in the box is reached at a narrow tape point. -/
public theorem coverage : Usually (∀ {n} (r : Reel n) (l : ℋ Kit.Lens) (σ : ℋ Seed),
    r.Valid → Ev l.Ok → Ev (r.seed l r.p = σ) →
    ∀ u : ℋ (X 4), Ev (box l σ u) →
    ∃ y : ℋ (X 4),
      r.On l y (lab l (r.L l r.p) u) ∧
      Ev ((album l).Narrow y ∧
        y 3 + l.t = u 0 ∧
        y 3 ≤ (rail l).mast ∧
        (r.reed l).fwd (rail l) (r.tube l) r.p y + (album l).offset = u) ∧
      (Ev ((X.tail u) 0 = σ.z - 3 * shutter) → ¬ K.Lo 0 ((album l).s.rc y))) := /-impl-/ by
  generic e =>
    have := demand% ladder
    have := demand% Admiralty.atlas
    intro n r l σ hv ok he u hu
    exact Admiralty.Tape.cover ⟨hv, ok⟩ he hu

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Wharf
