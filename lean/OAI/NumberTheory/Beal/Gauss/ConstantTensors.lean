module
public import OAI.NumberTheory.Beal.Gauss.Core
import OAI.NumberTheory.Beal.Gauss.MeanFormula
import OAI.NumberTheory.Beal.Gauss.Extend
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global

/-!
## A Gauss system satisfying product formula on constant tensors
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Gauss

public theorem exists_core {A K : Type} [Field K] [NumberField K]
    [Field A] [CharZero A] [IsAlgClosed A] [Algebra.IsAlgebraic ℚ A]
    (i : K →+* A) : ∃ S : System i, Core S := by
  obtain ⟨H,h⟩ := OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf A
  obtain ⟨B,_,_,a,e⟩ := exists_extending A
  exact core_of_prices h e i

end OAI.NumberTheory.Beal.Gauss
