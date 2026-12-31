module

public import OAI.Analysis.AsymptoticField.ElemBasic
public import OAI.Analysis.AsymptoticField.StandardScale.ArchBase

import OAI.Analysis.AsymptoticField.Growth

/-!
# Identifying the reference log-scale as a logarithm
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

public noncomputable section

namespace AsymptoticField

theorem clog_cpowN_one [Scale] : clog (cpowN 1) = clogN :=
  ((represents_cpowN 1).clog (cpowN_pos _).ne').eq
    (by simpa only [scalePower_one] using represents_clogN)

end AsymptoticField

end

end OAI.Analysis
