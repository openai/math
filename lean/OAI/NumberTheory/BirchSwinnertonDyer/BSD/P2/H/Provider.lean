module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Compat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Output

/-! # Qualities of the arithmetic categories to furnish -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

/-- Qualities to retain at each step, beginning with the component
arithmetic category over one field `F`. At that step we have
matrix data over `F` only (`OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Data`); `Provider` includes
matrix data compatible with place shifts at every level.
-/
structure Qualities (A : Arith) : Prop where
  frame : FrameCompat A
  deck : Nonempty (BitDeck A)
  neutral {m : ℝ} (hm : 0 ≤ m) : ∃ X : A.C, Neutral X ∧ mass X = m

/-- Qualities with matrices over all fields. -/
structure Provider (A : Arith) [Shifts A] : Prop extends Qualities A where
  world : BSD.H.Mat.World A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
