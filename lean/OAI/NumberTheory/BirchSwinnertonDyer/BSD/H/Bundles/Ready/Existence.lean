module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Realize

/-!
# Decorated extension theorem
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.H.Bundles

open SharedCat

variable {R G : Type u}
    [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory G] [Abelian G] [Length G]
    {D : Decoration R} {F : R ⥤ G} [F.Additive]
    (s : Scheme D F)

variable [MonoidalCategory G] [SymmetricCategory G] [Linear ℚ G] [TensorExact G]
    [Length.Complete G] [Length.Multiplicative G] [F.Braided]


theorem Ready.exists_extension {s : Scheme D F} (r : Ready s) :
    Nonempty (Extension r) := by
  exact extension_impl r

end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
