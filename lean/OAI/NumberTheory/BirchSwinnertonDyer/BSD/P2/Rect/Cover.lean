module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.KernelBasic

/-!
The non-strict anchor version of the pair kernel tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open SharedCat Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory


variable [Abelian C] [Length C] [Length.Complete C]
  [Finite I] {V : Net (I → Pole) C} {o : I → ℝ}
  {i j : I} {a b : Pole} {p : Profile}

theorem pairKernel_le (h : BoxLaw o V) (B : I → Pole) (ij : i ≠ j)
    (hp : Continuous p) (hc : p.Covers a b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairKernel V B i j p ≤ cut V B i ha ⊔ cut V B j hb := by
  exact h.le_query ij hp hc ha hb

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
