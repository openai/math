module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Dime
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Seal

/-!
# Binomial expansion
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression

open Filter

universe u

theorem binomial {I K : Type} [Fintype K] {P : K → Pencil}
    (i : I) (C J : ℕ) {ε : ℝ} (hε : 0 < ε) (p : Finset (TSec P × ℚ≥0))
    (q : Finset (Chord P)) :
    ∀ᶠ N in atTop, Success.{u} i C J ε p q N := by
  exact estimate i C J hε p q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression
