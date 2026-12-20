module
public import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Empty
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldGood
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

namespace OAI.NumberTheory.BSD.RADCOM.C05

/-- Simultaneous face restrictions. -/
public class WorldGeneration : Prop where
  generate {T : Tower} [T.Laws] {C : Sheet} [C.Ab] [C.Length] [C.Ranked]
      [C.Tensor] [C.Rectangle] [C.Biexact] [C.ProductLength]
      [C.Linear KB] [C.Compatible KB]
      {P : Padded T C} {k : Kinds} {pool : Set ℕ}
      (hP : P.IsTwo k pool true) (hinf : ∀ b : Bool, {i ∈ pool | k i = b}.Infinite) :
    ∃ Y : PadGrid T C, Y.base = P ∧ (World.mk Y k pool).Good

end OAI.NumberTheory.BSD.RADCOM.C05
