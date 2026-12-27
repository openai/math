module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Energy.Box

/-!
# Index on series
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open _root_.CategoryTheory CategoryTheory BSD.SharedCat

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C] {X : C}
  {G : Grid (End X)} {P : G.Pair} {p : Nat.Primes} {r B : ℝ} {U : Slot P r}

/-- The finite-matrix definition is equivalently a rank on series. -/
lemma Paint.rank_imageWindow (D : Paint p U) (h : 0 ≤ B * r) (t : ℝ) :
    RankEq (imageWindow D.slot t (t + B * r))
      (density len P * r * (B * r) - D.index len B t) := by
  simpa [Paint.index] using (Energy.rank_full D (le_add_of_nonneg_right (a := t) h)).1

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
