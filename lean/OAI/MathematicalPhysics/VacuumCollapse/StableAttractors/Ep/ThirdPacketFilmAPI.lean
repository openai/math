module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFilm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FilmWork

-- internal

/-!
# Affine LF dependence and cap/continuity tests in print coordinates

Film implementation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section

open scoped Tactic.Generic

theorem filmKit : Usually FilmKit := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : FilmWork.Desk := demand% FilmWork.Desk.usually
    exact FilmWork.result

open ER

/-- Auxiliary coefficient at nominal print, through one derivative
(without the usual derivative loss). -/
theorem nom_grad_a : Usually (∀ (a : ℋ Bool) (x : ℋ (X 4)),
    Ev (fromPrint a 0 x ∈ Cyl.tube 1) → K.Bd 0 (grad4 (nom a).a x)) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : FilmWork.Desk := demand% FilmWork.Desk.usually
    exact FilmWork.nom_grad_a

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
