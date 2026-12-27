module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Inherit


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Wire

open _root_.CategoryTheory CategoryTheory SharedCat

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable [MonoidalCategory C] [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C]
variable {U V W : Wire C} {r s f : ℝ}

/-- Mixed pairs of subwires of a sharp wire are sharp.
Strictness for the embeddings is automatic. -/
theorem sharp_pair_subwires (_hr : 0 < r) (_hs : 0 < s) (hf : 0 < f)
    (hU : U.HasLengths r) (hV : V.HasLengths s) (hW : W.HasLengths f)
    (h : W.square.IsSharp (f*f))
    (i : U.toFunctor ⟶ W.toFunctor) (hi : ∀ p, Mono (i.app p))
    (j : V.toFunctor ⟶ W.toFunctor) (hj : ∀ p, Mono (j.app p)) :
    PairSheet.IsSharp (U.tensor V) (r*s) := by
    let g : Synthetic.Ready W f := ⟨hf,hW,h⟩
    let u : Synthetic.Label W := ⟨_,_,_hr,hU,i,hi⟩
    let v : Synthetic.Label W := ⟨_,_,_hs,hV,j,hj⟩
    exact g.sharpPair (Bool.rec (motive := fun _ => Synthetic.Label W) u v)

/-- Sharpness of a subwire. -/
theorem sharp_subwire (hr : 0 < r) (hf : 0 < f)
    (hU : U.HasLengths r) (hW : W.HasLengths f) (h : W.square.IsSharp (f*f))
    (i : U.toFunctor ⟶ W.toFunctor) (hi : ∀ p, Mono (i.app p)) :
    U.square.IsSharp (r*r) :=
  sharp_pair_subwires hr hr hf hU hU hW h i hi i hi

end Wire

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
