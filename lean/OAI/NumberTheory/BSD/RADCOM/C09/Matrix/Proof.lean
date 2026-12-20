module
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.MatrixLaw
import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.Iteration

namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky

public theorem matrixServiceProof [CenterService] : MatrixService where
  proveMatrix S _ :=
    have := CenterService.proveCenter S
    { center_repeat := S.center_repeat_eq
      center_expand := S.locally_expand
      continuous_spreadVol := S.spreadVol_continuous
      spreadVol_mono := S.spreadVol_monotone
      spreadVol_reindex := S.spreadVol_equiv
      spreadVol_elim _ _ _ _ := by
        rw [S.spreadVol_assoc, HMat.reduce, HMat.ul_block, HMat.ur_block, HMat.lr_block]
      spreadVol_no_spread := S.spreadVol_empty
      spreadVol_all_spread := S.spreadVol_full }

end OAI.NumberTheory.BSD.RADCOM.C09.Sky
