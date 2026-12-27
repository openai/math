module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Wire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Mates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Tau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalCupInvariant

/-!
# Calibration and branch accounting
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
open Common Common.Hodge Module
open Function (Injective Surjective Bijective)

variable {p : Nat.Primes}


open Brand

lemma On.negative {b : Branch p} {n : ℤ} (h : On b n) : On (-b) (-n) := by
  rw [← h]; exact Int.cast_neg _

/-- Pairing matrix in the fixed basis. -/
structure Strike (V : Hue p) where
  q : Matrix (Fin 2) (Fin 2) ℤ_[p]
  unit : IsUnit q.det
  pair (n : ℤ) : CRep.Pair (V.atT n).V (V.atT (-n)).V (tateQ ℚ_[p] p 1)
  entry (n i j) : (pair n).map (V.b i) (V.b j) = (q i j : ℚ_[p])

structure Accounts (V : Hue p) where
  wire (b : Branch p) : Wire V b
  calibrate (L : V.V.ZLattice p) (h : V.c.Mates L)
    (b : Branch p) (n : ℤ) (hn : On b n) (x : (V.atT n).Frame) :
    pitch p ((wire b).origin n hn x) = ((L.tateTwist n).tau x : ℝ)
  coin (P : Strike V) (b : Branch p) : (Λ p)ˣ
  duality (P : Strike V) (b : Branch p)
    (n : ℤ) (hn : On b n) (x : (V.atT n).Frame) (y : (V.atT (-n)).Frame) :
    ev p n (coin P b) * (wire b).origin n hn x *
      (wire (-b)).origin (-n) hn.negative y =
    (Matrix.of fun i j =>
      tateQ.inv p (ratPlace p).prolong.toRingHom ((P.pair n).cup (x i) (y j))).det

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
