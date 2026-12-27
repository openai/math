module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Cargo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Voucher
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Pass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Forecast

/-!
# Parcel flight, primary cargo
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Columns Passport P2
open scoped _root_.Matrix

/-- Integral path vector on a parcel flies, with exact augmentations. -/
theorem Coeff.Parcel.flight {A : Coeff} (w : A.Parcel) (R : Realization) [R.World] :
    Fly R A (w.value w.arc) {b | ∀ p, w.value p ⬝ᵥ b = w.value w.arc ⬝ᵥ b} := by
  exact parcel_flight R w

/-- Every integral vector of a primary alphabet system flies. -/
theorem Passport.cargo_primary (R : Realization) [R.World] (A : Coeff) (ha : A.IsPrimary) :
    Cargo R A := by
  exact cargo_customs R (Primary.customs_top ⟨A,ha⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
