module

public import OAI.ArithmeticGeometry.Langlands.WeilHeightFacts.WeilHeightAPI
import OAI.ArithmeticGeometry.Langlands.HeightProof.Local
import OAI.ArithmeticGeometry.Langlands.HeightProof.Roots

/-!
# Proof of the height estimates
-/

namespace OAI.ArithmeticGeometry.Langlands

public theorem weilHeightFacts : WeilHeightFacts where
  projHeight_eq := HeightProof.projHeight_eq
  projHeight_map := HeightProof.projHeight_map
  weilHeight_eq := HeightProof.weilHeight_eq
  weilHeight_map := HeightProof.weilHeight_map
  weilHeight_nonneg := HeightProof.weilHeight_nonneg
  weilHeight_zero := HeightProof.weilHeight_zero
  weilHeight_one := HeightProof.weilHeight_one
  weilHeight_rat := HeightProof.weilHeight_rat
  weilHeight_natCast := HeightProof.weilHeight_natCast
  weilHeight_inv := HeightProof.weilHeight_inv
  weilHeight_neg := HeightProof.weilHeight_neg
  weilHeight_pow := HeightProof.weilHeight_pow
  weilHeight_mul_le := HeightProof.weilHeight_mul_le
  weilHeight_div_le := HeightProof.weilHeight_div_le
  weilHeight_add_le := HeightProof.weilHeight_add_le
  weilHeight_sub_le := HeightProof.weilHeight_sub_le
  weilHeight_prod_le := HeightProof.weilHeight_prod_le
  weilHeight_sum_le := HeightProof.weilHeight_sum_le
  weilHeight_denom := HeightProof.weilHeight_denom
  weilHeight_denomIdeal := HeightProof.weilHeight_denomIdeal
  house_le_weilHeight := HeightProof.house_le_weilHeight
  weilHeight_le_house := HeightProof.weilHeight_le_house
  log_abv_le_weilHeight := HeightProof.log_abv_le_weilHeight
  place_le_weilHeight := HeightProof.place_le_weilHeight
  weilHeight_root_le := HeightProof.weilHeight_root_le

end OAI.ArithmeticGeometry.Langlands
