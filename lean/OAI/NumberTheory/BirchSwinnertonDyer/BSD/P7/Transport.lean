module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Impl


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open Filter
universe u

theorem transport (p : Plan) (h ε : ℝ) (hh : 0 < h) (hε : 0 < ε) :
    ∀ᶠ n in atTop, TransportBound.{u} p n h ε := by
  exact Transport.result p h ε hh hε

theorem shear_transport (p : Plan) (h ε : ℝ) (hh : 0 < h) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ShearBound.{u} p n h ε := by
  exact Transport.shear_result p h ε hh hε

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
