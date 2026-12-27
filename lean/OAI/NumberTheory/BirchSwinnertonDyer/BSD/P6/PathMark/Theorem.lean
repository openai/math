module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Finish

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open Common Plate

/-- Path realization via moving punctures. -/
public theorem motion (E : EC ℚ) (m : ℤ) {U : Cord meshQ} {i p}
    (h : (E.qp.cordOne.twist m).SeqQ U (Cord.unit meshQ) i p)
    (hu : U.Honest) (s : Rig.Ready E.qp m U i p) :
    ∃ d, Nonempty (Ticket U p d) := by
  exact E.motion_impl m h hu s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
