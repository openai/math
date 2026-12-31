module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Grant

/-!
# Wages of cyclic turn vectors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
namespace ArithmeticShtukas

open LatticeModifications AG AG.Space Cyclic

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
    (g : Config F) (l : g.setup.Scope p)

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p.val l.ground.k g.n g.setup.Emb]
  [Crossing p.val l.ground.k g.n g.setup.Emb]

/-- Cyclic turn vector at initial configuration. -/
def Config.turnClass {roots : g.setup.Emb → Fin g.n → ℂˣ}
    (t : TurnStates g.d roots (markedTurns (l.setting Unit).wtRep))
    (z : t.orbit.V) : g.HolderClass l :=
  MarkCH.transfer (l.setting Unit).wtRep (g.sash_word l)
    (t.state (g.d.initial l.perm) z)

end ArithmeticShtukas

end OAI.NumberTheory.Langlands
