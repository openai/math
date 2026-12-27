module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Tray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Balance

/-!
# Transfer principle: model computes gap
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge Module
variable {p : Nat.Primes} {K : Base p} {b : K} {D : ColumnDisc K b}


/-- A based model computes the intrinsic price difference. -/
lemma Tray.Setup.gap {A : Tray D} (s : A.Setup) (ha : A.Ready) {ι κ : Type}
    (x : Basis ι K A.bot.H1) (y : Basis κ K A.top.H1) :
    A.gap x y = s.balance x y := by
  exact s.gap_impl ha x y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
