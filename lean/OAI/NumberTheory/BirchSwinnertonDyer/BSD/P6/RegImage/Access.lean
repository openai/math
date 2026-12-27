module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Unfold

/-!
# Regulator image in terms of the chosen source
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage

open Common Plate


theorem reg_range (E : EC ℚ) (n : ℕ) (hn : 1 ≤ n) :
    reg E (n+1) = (ledger E n hn).reg.range := by
  rw [reg_eq,register,_root_.dite_eq_left hn]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage
