module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Grove
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldGood
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Good

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

/-- Construction of shift and comparisons. -/
class Cultivation : Prop where
  good {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {v} {G : Grove C v} (h : G.OK W) :
    (G.orchard W).Good

namespace Grove.OK
export Cultivation (good)
end Grove.OK

end OAI.NumberTheory.BSD.RADCOM.C05.Post
