module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galaxy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.TurnStates

/-!
# Creator state at a restored lag
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

namespace TurnStates

variable {d : Donor K} {C : TurnSpaces g.Emb (g.perm d.F)}
    {roots : g.Emb → Fin g.n → ℂˣ}
    (t : TurnStates g.d roots C)

lemma state_refund {k} (hk : g.Fixes (d.frobs k))
    (a : TurnConfig g.d (g.perm d.F) (g.d.low ++ g.d.high))
    (ho : a.order = g.d.order) (ha : a.turn = (g.d.highFold k).turn) :
    t.state a (t.orbit.refund d k) =
      t.state (g.d.initial (g.perm d.F)) t.orbit.z := by
  have he : a.turn = 0 + g.d.fullTurns (g.perm d.F) (g.lapsAt d k) := by
    rw [ha, zero_add, g.fullTurns_lapsAt d hk]
  rw [← t.state_move (g.d.initial _) a _ ho he, DetOrbit.move_refund]

end TurnStates
end OAI.NumberTheory.Langlands.ArithmeticShtukas
