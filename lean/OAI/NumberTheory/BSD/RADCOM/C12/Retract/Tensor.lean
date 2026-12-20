module

public import OAI.NumberTheory.BSD.RADCOM.C12.Retract.Sheet
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-! # Tensor products of retracts -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Retract
open Arr Ob

variable {C : Sheet} [C.Tensor] {X Y A B X' Y' A' B' : C.Ob}
  {i j k l p q r s f g f' g' : C.Arr}

theorem mul (R : Retract X X' i p) (S : Retract Y Y' j q) :
    Retract (X*Y) (X'*Y') (i*j) (p*q) := by
  rcases R with ⟨_,_,u⟩
  rcases S with ⟨_,_,v⟩
  exact ⟨by wt, by wt, by rwₒ [← comp_mul_comp, u, v, id_mul]⟩

theorem Sq.mul {R : Retract X X' i p} {S : Retract Y Y' j q}
    {T : Retract A A' k r} {U : Retract B B' l s}
    (hf : R.Sq S f f') (hg : T.Sq U g g') :
    (R.mul T).Sq (S.mul U) (f*g) (f'*g') := by
  rcases hf with ⟨_,_,c,d⟩
  rcases hg with ⟨_,_,c',d'⟩
  rcases R with ⟨_,_,_⟩
  rcases S with ⟨_,_,_⟩
  rcases T with ⟨_,_,_⟩
  rcases U with ⟨_,_,_⟩
  exact ⟨by wt, by wt, by rwₒ [← comp_mul_comp, c, c', comp_mul_comp],
    by rwₒ [← comp_mul_comp, d, d', comp_mul_comp]⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Retract
