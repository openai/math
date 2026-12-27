module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Scheme.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Envelope.Realize

/-!
# The arithmetic abelian envelope
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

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

theorem Scheme.exists_model (h : s.Framed) : Nonempty s.Model := by
  exact Envelope.exists_model s h

end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
