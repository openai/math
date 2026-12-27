module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Cyl.Tensorization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Cyl.Realize

/-!
# Existence of tensorization (interface)
-/

public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory BraidedCategory
open SharedCat

variable {R A : Type u}
  [SmallCategory R] [MonoidalCategory R] [SymmetricCategory R]
  [SmallCategory A] [Abelian A]
  {F : R ⥤ A}
  {X Y Z X' Y' Z' : R}

namespace Cyl

/-- The tensorization theorem: realization with precisely the retained cuts. -/
theorem Retains.tensorize [Preadditive R] [HasBinaryBiproducts R] [MonoidalPreadditive R]
    [Length A] [Length.Complete A] [F.Additive]
    {c : Cyl F} {K : ∀ X : R, Set (Subobject (F.obj X))} (h : c.Retains K) :
    ∃ T : c.Tensorization, T.cuts = K := by
  exact h.tensorize_impl

end Cyl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
