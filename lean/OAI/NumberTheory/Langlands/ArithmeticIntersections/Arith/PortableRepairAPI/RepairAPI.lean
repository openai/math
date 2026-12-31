module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.Valid

/-! # Repair at a prime window (P4) -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class PortableRepairAPI : Prop where
  repair (B : Base) [B.Valid] (p : Nat.Primes)
    (X : B.R.N) (A : B.R.Bundle) (f : Mor A.obj (B.R.nObj X)) (hf : f.Monic) :
    ∃ Y E : B.R.N, len B.R.N E = 1 ∧
      ∃ (L : B.R.Bundle)
        (g : Mor L.obj (B.R.nObj Y))
        (h : Mor L.obj (A.tensor (B.R.ofN E)).obj),
        ∀ a b, (((B.prime p).reduce a b).map g).IsIso ∧
          (((B.prime p).reduce a b).map h).IsIso

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
