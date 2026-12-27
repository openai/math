module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.FullSystem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Cascade


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
namespace BSD.P4.Rect
open SharedCat P3.Stars

universe v
variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C] {X : Raw p C}

namespace Valid
variable [fl : Flooring p] (x : Valid X) {r : Rate p} {J : Finset ℝ}

/-- Duplication then flatten: monicity range. -/
lemma FA_mono (s : StableOn X r ↑J) (n : ℤ) (hn : n+1 ≤ J.card) :
    Mono ((coH J n).map x.FA) := by
  exact x.theatre.FA_mono s n hn

lemma FA_iso (s : StableOn X r ↑J) (n : ℤ) (hn : n+2 ≤ J.card) :
    IsIso ((coH J n).map x.FA) := by
  exact x.theatre.FA_iso s n hn

lemma F_cofaces {A : Set ℝ} (s : StableOn X r A) (u : Sharp.Cofaces x.A A) :
    Sharp.Cofaces x.F A := by
  exact x.theatre.F_cofaces s u

end Valid

end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
