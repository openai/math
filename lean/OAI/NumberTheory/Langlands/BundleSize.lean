module

public import OAI.NumberTheory.Langlands.FullSub.AbelFullSub
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenSize

/-!
# Size of bundle category
-/

public section

namespace OAI.NumberTheory.Langlands
open Cardinal

theorem FullSub.sizeLE {C : Ac} (S : FullSub C) {κ} (h : C.SizeLE κ) : S.cat.SizeLE κ where
  obj := (mk_le_of_injective Subtype.val_injective).trans h.obj
  mor X Y := h.mor X.1 Y.1

namespace ArithmeticIntersections.Arith

theorem SizeLE.bdl {R : Arith} {κ} (h : R.SizeLE κ) (hi : ℵ₀ ≤ κ) :
    R.B.SizeLE κ where
  obj := by
    change #R.Bundle ≤ κ
    apply (mk_le_of_injective (f := fun A => Token.fiber A.iso) ?_).trans (h.token hi)
    rintro ⟨⟩ ⟨⟩ e
    cases e
    rfl
  mor X Y := h.c.mor _ _

end ArithmeticIntersections.Arith
end OAI.NumberTheory.Langlands
