module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent.Fuse

/-!
# Recognition for paired towers
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent

open Hub Cyc

variable {p : Nat.Primes}

/-- Recovering the field from ramification breaks (given the action of S). -/
theorem match_iso {C D : Column p} (h : C.Closed) (h' : C.Match D) :
    ∃ f : C.F ≃+* D.F,
      (∀ x, ‖f x‖ = ‖x‖) ∧
      (∀ j : J p, ∀ x, f (j • x) = j • f x) ∧
      (∀ x, f (C.S x) = D.S (f x)) ∧
      ∀ g : C.F →+* D.F,
        (∀ x, ‖g x‖ = ‖x‖) →
        (∀ j : J p, ∀ x, g (j • x) = j • g x) →
        ∀ x, g x = f x := by
  exact recover h h'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent
