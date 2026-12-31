module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.MotionAction
public import OAI.NumberTheory.Langlands.WireSys.RightAct.WireCorrespondence

/-!
# Intermediate-systems theorem (dl:tower)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

open ArithmeticIntersections


open WireSys

/-- The continuous right motion/permutation action on the completed product
is faithful. For a compact subgroup the restricted action has the Galois
correspondence, including extensions to embeddings into a larger tensor rank
realization; see `Correspondence`. -/
structure Tower.GaloisLaws {B : Base} [B.R.NeutralTensor]
    (T : Tower B) (J : Type) [Finite J] : Prop where
  continuous : (T.dance J).IsContinuous
  faithful : Function.Injective (T.dance J).act
  correspondence (H : Subgroup (Shuffle T.Z J))
      (h : IsCompact (H : Set (Shuffle T.Z J))) :
    ((T.dance J).comp H.subtype).Correspondence

class ProductGaloisAPI : Prop where
  laws {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    (J : Type) [Finite J] : T.GaloisLaws J

end OAI.NumberTheory.Langlands.FundamentalCurve
