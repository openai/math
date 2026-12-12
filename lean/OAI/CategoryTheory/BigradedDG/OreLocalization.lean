import OAI.CategoryTheory.BigradedDG.BarLocalization
import OAI.CategoryTheory.DG.OreLocalization

/-!
The chain construction realizes Ore localization for enhanced arrows.
-/

namespace OAI.CategoryTheory.BigradedDG.BarLocalization

noncomputable section

open DG

instance : HasOreLocalization where
  strict ore := ⟨(localization ore).target,
    DGLocalization.FunctorOver.of (localization ore).map.functor, (localization ore).loc⟩
  fractions := ⟨moduleLocalization⟩

end

end OAI.CategoryTheory.BigradedDG.BarLocalization
