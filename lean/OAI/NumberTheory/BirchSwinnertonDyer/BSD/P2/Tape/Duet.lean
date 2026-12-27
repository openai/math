module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Wall
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Pitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Chorus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Unison

/-!
# The braid and profile walls
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

variable [Shifts A] [H.Good A] {T : Tape A} [T.Good] [T.Detection] [Neutral X]

variable (T)

lemma core_tone_patch (K : Finset (Knot F X)) (t : ℝ) :
    T.Core F ((tone (patch K 1)).level t) :=
  (T.orbit_patch K t).core

lemma pull_radix_cut_place {a b d : ℝ} (hab : a ≤ b)
    (hd : 0 ≤ d) {K : Level} {v : Place K} {q : Nat.Primes} (hq : v.below ℚ ≠ .finite q) :
    pullCut (T.radix q a b) (T.cut b (d • (Cell.place K v).pole)) =
      T.cut a (d • (Cell.place K v).pole) :=
  T.pull_mute hab hd hq

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
