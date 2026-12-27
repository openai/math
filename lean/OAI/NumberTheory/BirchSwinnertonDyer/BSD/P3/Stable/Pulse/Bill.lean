module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spoke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Defs

/-!
# The signal's price
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

namespace Pulse
variable (P : Pulse)

def heat : ℝ := (P4.Spoke.profile (fun _ => P.w)).energy

/-- The charge per k-test. T absorbs fixed root adjustments. -/
def bill (k : ℕ) (T ε : ℝ) : ℝ :=
  ((ε^2 + T)*(P.h*ε)^k + k*P.heat*(P.h*ε)^(k-1)) / (ε^2 * P.width ε ^ k)

def error : ℝ := 3*P.h^2*P.heat

end Pulse
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
