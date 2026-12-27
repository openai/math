module

public import OAI.NumberTheory.BirchSwinnertonDyer.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.Window

/-!
# Prime-conductor contact in Hub coordinates
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD Common P8

namespace BSDSpec.Conductor.Character
open Abelian

variable {q p : Nat.Primes} {n : ℕ} [NeZero n]
    {E : AV ℚ} (χ : Character q n) (P : Biext E.toGS E.toGS)

lemma isContact_iff (hn : ∃ a, n = p.val ^ a)
    (hc : E.ComponentUnit p.val) (hg : E.GoodAt (ratPlace q))
    (H : Hub E.spec χ.κ) (C : Completions ℚ) (y z : E.pts ℚ) (b : QModZ) :
    H.IsContact C P.spec y z b ↔
      E.localizeShort n q (Modn.mk n y) = 0 ∧ E.localizeShort n q (Modn.mk n z) = 0 ∧
        χ.contact P y z = b := by
  rw [Wheel.hub_unique E χ.κ (Wheel.basisEmb _) H, Wheel.isContact_iff,
    ← χ.isLocal_iff hn hc hg y, ← χ.isLocal_iff hn hc hg z]
  rfl

end BSDSpec.Conductor.Character

end OAI.NumberTheory.BirchSwinnertonDyer
