module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.CM23.CM23
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pos

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.P6.CM23 BSD.Common
open scoped ComplexOrder

public theorem BSDSpec.CM23.result : BSDSpec.CM23.Result := by
  refine transport rank_t sha_t sha_e order_t ⟨order_e,?_⟩
  have p := X.leadingCoeff_pos
  rw [EC.leadingCoeff,rank_order_e] at p
  rw [show (2 : ℕ).factorial = 2 by rfl, Nat.cast_ofNat] at p
  rw [← Complex.ofReal_mul, ← abs_deriv]
  exact (RCLike.norm_of_nonneg' p.le).symm

end OAI.NumberTheory.BirchSwinnertonDyer
