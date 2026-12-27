module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pos
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.API
import OAI.NumberTheory.BirchSwinnertonDyer.Row


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Moments
open Common

theorem upper (E : EC ℚ) (hr : E.analyticRank = 2) (hN : E.conductor ≤ 389) :
    E.leadingCoeff.re < 1.290 := by
  have := EC.halfPlane
  rw [← EC.page_B]
  exact ((E.page_row hN).upper hr).trans (by norm_num)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Moments
