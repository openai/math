module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin

/-! # Site for evaluating edge columns -/
public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Raw
open P4 Common P2 Sense SharedCat

variable {C : Context}

namespace Cabin

/-- Sensor at the cabin and precision. -/
abbrev sonde (r : Cabin C) (p : Nat.Primes) (n : ℕ) : Sense C.R p r.I :=
  ⟨n,r.refined⟩

/-- Setup to evaluate Lens columns. Enforced seam condition is the
transpose of the spoke, or any larger E. -/
structure Looks (r : Cabin C) (D : Sheet C) (a : Spokes) (x y : ℝ) (E : Cut Seam) : Prop
    extends r.Covers D a where
  center : a.root = x
  leaf : a.Leaf y
  le : (a.spoke y).seam.transpose ≤ E.val


end Cabin
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
