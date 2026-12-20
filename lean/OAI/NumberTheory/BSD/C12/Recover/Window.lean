module

public import OAI.NumberTheory.BSD.C12.Recover.Realization
public import OAI.NumberTheory.BSD.C12.Division.Window

@[expose] public section

namespace OAI.NumberTheory.BSD.C12.Recover
open RankCircuits.EC (Geo)

class WindowAPI : Prop where
  /-- From a realization to a frame and arbitrarily precise windows. -/
  exists_window {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {a : ℕ}
    (E : Geo) (r : Realization s a) :
    ∃ v : Fin (4*a) → C11.Multi a, LinearIndependent ℝ v ∧
      ∀ ε : ℝ, 0 < ε → Nonempty (s.Window E v ε)

end OAI.NumberTheory.BSD.C12.Recover
