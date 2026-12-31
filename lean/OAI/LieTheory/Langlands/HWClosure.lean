module

public import OAI.LieTheory.Langlands.HWAPI
public import OAI.LieTheory.Langlands.RootClosure
import OAI.LieTheory.Langlands.SubTor.Chamber.Multiplicity
import OAI.LieTheory.Langlands.SubTor.Chamber.Existence
import OAI.LieTheory.Langlands.SubTor.Chamber.Dimension

/-!
# Closure for highest weights
-/

namespace OAI.LieTheory.Langlands

public instance : HWTheory where
  instHWTheory _ _ _ := {
    isTopWeight_highest C hT σ := (C.weyl_character hT σ).1
    highest_injective C := C.injective_highest
    exists_highest C := C.realizes_highest
    alternant_rho C hT := (C.denominator_eq hT).symm
    denominator_mul_formalChar C hT σ := (C.weyl_character hT σ).2.2
    weyl_dimension C := C.dimension_formula
    coeff_highest_add_rho C := C.coeff_denChar_highest
    mult_le_count C := C.multiplicity_le_count
    mult_eq_count C := C.count_of_maximal
  }

end OAI.LieTheory.Langlands
