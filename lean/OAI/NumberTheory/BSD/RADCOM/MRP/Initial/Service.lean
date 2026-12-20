module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Warm
public import OAI.NumberTheory.BSD.RADCOM.MRP.Catalytic
public import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Empty
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldGood
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

namespace OAI.NumberTheory.BSD.RADCOM.C05

/-- Initial terms from separation. -/
public class InitialSeed : Prop where
  warm {T : Tower} [T.Laws] {C : Sheet} [C.Ab] [C.Length] [C.Complete]
      [C.Tensor] [C.Rectangle] [C.Biexact] [C.ProductLength] [C.Catalytic]
      [C.Linear KB] [C.Compatible KB]
      {W : World T C} [W.Good]
      (hperm : HasPerm C) (hbase : W.base.IsTwo W.k W.pool true)
      (htri : TensorTriangles W.empty W.k W.pool)
      {work : Set ℕ} (hwork : work ⊆ W.pool)
      (hinf : ∀ b : Bool, {i ∈ work | W.k i = b}.Infinite) :
    W.Warm work

end OAI.NumberTheory.BSD.RADCOM.C05
