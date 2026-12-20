module
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Amp
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

/-!
# Service: categorical API of power filtrations

For any good split of nonempty words,
`splitTen` acts by identities. `rowsTensor` gives the column-cuts product
rule in this situation. (Taking equal lengths for chained filtrations
upgrades the inequality to equality.)
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Sheet.Fil

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
variable {γ : Type} [Finite γ]

structure PowerFacts (f : C.Fil γ) : Prop where
  valid (I : Type) [Fintype I] [Nonempty I] :
    (f.power I).Valid
  mass {I : Type} [Fintype I] [Nonempty I] (x : I → γ) :
    len ((f.power I).hi x) - len ((f.power I).lo x) =
      ∏ i, (len (f.hi (x i)) - len (f.lo (x i)))
  chain [LinearOrder γ] (hf : f.Chain)
      (I : Type) [Fintype I] [Nonempty I] :
    ∃ _ : LinearOrder (I → γ), (f.power I).Chain
  unique (I : Type) [Fintype I] [Unique I] (ι : Type) [Finite ι] (U : C.Cut)
      (hU : U ≤ (f.base.cols ι).full) :
    ((f.power I).cols ι).cut U = (f.cols ι).cut U
  rowsTensor {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      [Nonempty I] [Nonempty J] [Nonempty K] {e : J ⊕ K ≃ I} (he : GoodSplit e)
      (ι κ : Type) [Finite ι] [Finite κ] {U V : C.Cut}
      (hU : U ≤ ((f.power J).base.cols ι).full)
      (hV : V ≤ ((f.power K).base.cols κ).full) :
    (f.power J).gr.rowsTensor (f.power K).gr ι κ
        (((f.power J).cols ι).cut U) (((f.power K).cols κ).cut V) ≤
      ((f.power I).cols (ι × κ)).cut
        ((f.power J).base.rowsTensor (f.power K).base ι κ U V)

end Sheet.Fil

class C11.PowerService : Prop where
  facts {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
      [C.Ab] [C.Biexact] [C.PureRects] [C.Complete] [C.ProductLength]
      {γ : Type} [Finite γ] {f : C.Fil γ} :
    f.Valid → f.PowerFacts

end OAI.NumberTheory.BSD.RADCOM
