module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Offering
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Premiere.Reissue
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Public

/-! Charter: the recipe can be read with any split donor -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications _root_.Filter HalfDay
open scoped AG.Concrete Concrete

variable [Zenith]

namespace Offering

@[expose] public noncomputable def atDonor {t} (o : Offering t)
    (d : Donor t.W.T.K) (hd : d.p ∉ o.r.S) (split : t.g.SplitAt d) : Offering t :=
  { o with r := o.r.atDonor d hd split }

public theorem reissue :
    ∀ᶠ t in season, ∀ (o : Offering t) d hd split,
      (o.atDonor d hd split).display = o.display := by
  filter_upwards [eventually_public] with t h o d hd split
  have plays := (h o.p o.b o.e).plays
  unfold display atDonor
  exact congrArg (Workshop.display t.g t.W.T o.b)
    (o.r.reissue plays.trials (plays.agrees o.r.hS _) d hd split)

end Offering
end OAI.NumberTheory.Langlands.ArithmeticShtukas
