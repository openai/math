module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Vault
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Underwrite

/-!
# Existence of a ledger
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage

open Common Plate


variable (E : EC ℚ) (n : ℕ)

theorem treasury (hn : 1 ≤ n) : Nonempty (Ledger E n) :=
  underwrite E n hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage
