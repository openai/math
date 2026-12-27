module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Eta
public import OAI.NumberTheory.BirchSwinnertonDyer.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Etale

/-! # Global maps compatible with η -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]

/-- If a global matrix preserves the lattices we can realize it at the
sensor as a sheaf map, with the given leg fee. -/
theorem exists_global (S : Sense R p I) (x y : Wrd I) (F : Matrix y.ι x.ι ℤ)
    (l : I → Leg)
    (h : ∀ i, (((S.grid y l i)⁻¹).val * F.castInt S.per.L * (S.basis x i).val).Descends
      S.per.incl) :
    ∃ f : Sat (S.X x) (S.X y) (LegTwist.legs l),
      ∀ (L : I → Leg) (hL : 0 ≤ L) (hl : l ≤ L)
        (k) (hx : (S.basis x).Clears k) (hy : (S.basis y).Clears k) (b),
      (f.relax (OrderHomClass.monotone LegTwist.legs hl)).comp ((S.eta y).out k hy b) =
        (∑ a, F b a • (S.eta x).out k hx a).relax
          (le_add_of_nonneg_left (map_nonneg LegTwist.legs hL)) := by
  exact S.exists_global_impl x y l F h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
