module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Treasury

/-!
# The regulator image from the ledger
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage

open Common Plate


/-- Our choice of motivic source and regulator. -/
def ledger (E : EC ℚ) (n : ℕ) (hn : 1 ≤ n) : Ledger E n :=
  Classical.choice (treasury E n hn)

/-- Regulator image (for m ≥ 2). -/
def register (E : EC ℚ) : (m : ℕ) → Submodule ℚ (Target E m)
  | 0 => ⊥
  | n+1 => if hn : 1 ≤ n then (ledger E n hn).reg.range else ⊥

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage
