module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Small

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Moon.Box

variable {X Y : Land} {f : X ⟶ Y} {p : Nat.Primes} {A : Box X}

/-- Finiteness: compact push preserves adicity. -/
theorem Adic.K (h : Adic p A) (v : Y.Inv p) (hf : Compact f) :
    Adic p (K! f A) := by
  exact adic_k_impl h v hf

theorem Adic.R_proper (h : Adic p A) (v : Y.Inv p) (hf : Proper f) :
    Adic p (R f A) := by
  exact adic_r_impl h v hf

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
