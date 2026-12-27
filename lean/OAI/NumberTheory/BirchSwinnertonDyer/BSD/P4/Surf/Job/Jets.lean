module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.JetData
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Couples

/-!
# Uniform jet comparison

Compare integral representatives of de Rham columns *modulo* leg
equations: the discrepancy after transport and uniform denominator
clearing factors through those equations. Hence one can further
descend for example to any slot or quotient imposing them.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P3 P2 SharedCat Surf Disk Common Hodge
open scoped SharedCat.Cut

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

variable {j : Job p ι} {E : Cut Seam}

/-- The column comparison holds with some uniform denominator. -/
theorem Surf.Job.couples (h : j.Valid E) (hc : E.val.Compact)
    {a b c d : ℝ} {k l : ℕ} {z} {u v}
    (x : j.X.Sprays j.cx a b k z u) (y : j.X.Sprays j.cy c d l z v) :
    ∀ᶠ M in Filter.atTop, Couples j E u v (k • Leg.band a b) (l • Leg.band c d) M := by
  exact Surf.Job.couples_impl h hc x y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
