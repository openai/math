module
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.CatService
import OAI.NumberTheory.BSD.RADCOM.C11.Power.Power
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length

namespace OAI.NumberTheory.BSD.RADCOM
open Finset Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Sheet.Fil.Valid
variable {C : Sheet} {γ : Type} [Finite γ] {f : C.Fil γ}

private theorem len_cell [C.Length] (hf : f.Valid) (i : γ) :
    len (f.hi i) - len (f.lo i) = (f.stack.part i).rk := by
  rw [← hf.obj]
  exact (hf.cell i).rk_obj.symm

variable [C.Tensor] [C.Rectangle] [C.Length]
  [C.Ab] [C.Biexact] [C.PureRects] [C.ProductLength]

private theorem powerFacts (hf : f.Valid) : f.PowerFacts where
  valid := hf.power
  mass {I} _ _ x := by
    rw [(hf.power I).len_cell, power_stack, Stack.word, Stack.tensors_part,
      map_ten' Ob.rk Ob.rk_one Ob.rk_mul, ten_eq_prod]
    exact prod_congr rfl fun i _ => (hf.len_cell _).symm
  chain h := h.chainable.power
  unique I _ _ ι _ U _ := by
    rw [power_unique, reindex_cols, reindex_cut]
  rowsTensor {I J K} _ _ _ _ _ _ {_} he ι κ _ _ {_ _} hu hv := by
    rw [power_good _ he, reindex_cols, reindex_cut]
    exact (hf.power J).lex_rowsTensor (hf.power K) ι κ hu hv

end Sheet.Fil.Valid

public theorem C11.powerService : C11.PowerService where
  facts := Sheet.Fil.Valid.powerFacts

end OAI.NumberTheory.BSD.RADCOM
