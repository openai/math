module
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet

/-!
Accessor for packed coordinates.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool

theorem jets_eq (C : Context) (p : Nat.Primes) :
    (fun P => P.jets p) = (JetImpl.payload C p).val := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
