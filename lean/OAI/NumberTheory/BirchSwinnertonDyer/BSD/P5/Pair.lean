module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Turn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Pin.Contract
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.LocalSystem

/-!
# Local paired recurrence

Whole-star lanes for the prime's tail system, short geometry, flags,
complexified invariant coefficient. See `localPairAdd_eq`, `tailRaw`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section
namespace BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory P4 Invariant P3.Vol P3.Paired Depth

variable {B : Basin} (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)
    (p : Nat.Primes) (hp : p ∉ S)

noncomputable def localPairAdd (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)
    (p : Nat.Primes) (hp : p ∉ S) :
    Entries S ⥤+ Pair (EntCat (Ban ℂ B.R.sat)) ℤ := by
  exact localPairImpl d S hs hp

abbrev localPair := (localPairAdd d S hs p hp).obj

end BSD.P5.Delta

end

@[expose] public section

namespace BSD.P5.Joint.Slot

open Delta P4 Invariant

/-- For every invariant coefficient, the slot computes the local
answer, including coefficient operations and the variable. -/
def Sounds {s : Setting} (u : Slot s) : Prop :=
  ∀ d : Datum s.B, (u.pin d).Reply s.p
    (onOp s.Y (localPair d s.S s.hs s.p s.hp) s.hy)

end BSD.P5.Joint.Slot

end
end OAI.NumberTheory.BirchSwinnertonDyer
