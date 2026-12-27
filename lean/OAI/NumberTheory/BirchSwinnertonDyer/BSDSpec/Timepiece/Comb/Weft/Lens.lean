module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.MotionAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Build
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Focus.Final


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat

universe u v

/-- Bring into focus. At a fixed finite configuration,
we can go to a new system showing the phase clearly
(if specified by transitivity, it's that one),
with a rank no higher or a stable rank no lower. -/
theorem Weft.focus
    {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
    {X : C} {G : Grid (End X)} (W : Weft G) {p : Nat.Primes} {mode : Option (Phase p)}
    (hX : 0 < len X) (hk : ((p : ℕ) : End X) = 0) (ne : Nonempty G.Kind)
    (hs : W.Seek p mode) {I : Type} [Fintype I] (F : G.Frame I) (a : Aim I) :
    ∃ (D : Type (max u v 1)) (_ : SmallCategory D) (_ : Abelian D) (_ : Length D)
      (Y : D) (N : Net I Y) (q : Phase p),
      Focus p (W.net F) N q ∧ (mode ≠ none → mode = some q) ∧
        a.score (W.net F) ≤ a.score N := by
  exact Focus.focus W hX hk ne hs F a

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
