module

public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
public import OAI.Analysis.AsymptoticField.Scalar

/-! # Col-specific norm rules for `trop` -/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section

namespace Tropical

attribute [trop_rule]
  norm_cpowN norm_fixed_le norm_ofNat_col
  norm_cre_le norm_cim_le norm_cI norm_wave

end Tropical

end

end OAI.Analysis.AsymptoticField
