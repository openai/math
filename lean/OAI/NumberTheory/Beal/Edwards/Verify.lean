module

public import OAI.NumberTheory.Beal.Edwards.Search

/-!
# Run the checker in the kernel

See Form for context/credits.
-/

public section

namespace OAI.NumberTheory.Beal.Edwards.Search

set_option Elab.async false
set_option maxHeartbeats 3000000

theorem zero_verified : loop 300 (fun i => zeroCase (i+1)) = true := by decide +kernel

theorem nonzero_verified : loop 768 (fun i => nonzeroCase (i+1)) = true := by decide +kernel

end OAI.NumberTheory.Beal.Edwards.Search
