module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Bolt
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Yoke.Alba
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Yoke.FoldQuilt

/-!
# Bolt construction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold

open scoped Ac
open FundamentalCurve LatticeModifications Slot

lemma yoke : Yoke none (some ()) := ⟨by decide, by decide⟩

namespace Bolt

open CategoryTheory.Langlands

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
    [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveDiagFlat]

def knurl (L : T.Lock) : Bolt L where
  pin z := yoke.fold L z
  none_eq x z := yoke.fold_i L z x
  some_eq x z := yoke.fold_y L z x

lemma repeats_knurl (L : T.Lock) [RankQuotients.{0}] [T.SecantLaws]
    (A : T.Atlas) [A.Valid] : (knurl L).Repeats := by
  intro z X Y x hx
  exact yoke.quilted_fold A z hx

variable [GenericKit.{0}]
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)]

lemma warm_knurl [Evaluators T.K] {d : Donor T.K} {g : TFun B.R.N (FB C)}
    {s : Still T.unary g} {f : Cantata d g}
    (hf : Chorus d s f) (L : T.Lock) (hL : d.good ≤ L.H)
    (r : Still L.unary g) (he : ∀ {X} (x : L.unary.pred X), s (L.unarySub.incl x) = r x) :
    (knurl L).Warm g d.F r (diary f) := by
  intro X x
  refine Eq.mp ?_ (yoke.matin_fold hf L hL x)
  congr 1
  exact funext fun k => he ((yoke.fold L (d.F ^ k)).sp x)

end Bolt
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
