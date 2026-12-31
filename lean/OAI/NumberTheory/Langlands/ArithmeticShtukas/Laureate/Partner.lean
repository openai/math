module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Last
public import OAI.NumberTheory.Langlands.PairHeart

/-!
# Reel partner
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open UpperHalfPlane LatticeModifications Replay ArithmeticGeometry.Langlands.Slot Fock

@[instance_reducible]
def partner (Y : RatSlot) (f : ℝ) {E : Ac.{0}} [Abel E] {Λ : Type}
    (r : Length E ℝ) (A : Λ → Reel E Y.Act) (l : Λ)
    (h : (A l).Preserves (Y.P I)) : Replay.Partner Y f where
  Left := E
  rank := r
  op := (A l).heart (Y.P I) h f
  Good := GoodReading r A (Y.P I)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
