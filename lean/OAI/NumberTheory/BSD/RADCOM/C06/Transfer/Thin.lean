module
public import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Services
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.DiagPart
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain

public section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Diagonal

variable (l : Finset ℕ) (i : ℕ)

theorem thin_valid : (WallDom.rat l).Valid (thin l i) :=
  (WallDom.valid_diagId l false).smul (eps_rat i)

theorem thin_posDef : (thin l i).PosDefOn l :=
  (HMat.posDefOn_diagId l).smul (eps_pos i)

theorem thin_diagonal : (thin l i).Diagonal :=
  (HMat.Diagonal.diagId l).smul _

theorem scale_mul_detP_thin : scale l i * ((thin l i).restr l).detP = 1 := by
  rw [thin, HMat.smul_restr, HMat.restr_diagId, HMat.detP_smul (eps_pos i).le, scale]
  simpa using inv_mul_cancel₀ (pow_ne_zero l.card (eps_pos i).ne')

end OAI.NumberTheory.BSD.RADCOM.C06.Diagonal
