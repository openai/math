module
public import OAI.NumberTheory.BSD.RADCOM.C10.Sweep.Law
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.MatrixLaw

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open C09

namespace Sweep

/-- Sweep estimates for symmetric center volumes (zero background). -/
class Service : Prop where
  of_sky {G : QGroup} {a : ℕ} (S : Sky G a) [S.MatrixLaw] :
    Law (fun D => S.center 0 D) a

end Sweep
end OAI.NumberTheory.BSD.RADCOM.C10
