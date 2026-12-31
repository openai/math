module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile

/-!
# Moving tests home
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

/-- `price:thm:home`: one phase dominates **all** tests on the patch. -/
class HomeAPI : Prop where
  home {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}
    (C : Room k s) {p} (hp : Active s p) :
    ∃ φ : Profile k I, φ.Phase p ∧ C.profile.cut p ≤ φ

end OAI.NumberTheory.Langlands.BlochKato.Price
