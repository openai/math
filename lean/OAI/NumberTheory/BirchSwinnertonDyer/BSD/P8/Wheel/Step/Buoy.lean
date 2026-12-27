module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Feeder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Basic

/-!
# The two uses of inflation-restriction for a cyclic step

`Sound` will be supplied on actual cyclic wheels, and allows us to work
in the coordinates over ℚ for the trace sequences etc.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Step

open Common GS Function

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m]
    {W : Wheel E n} {V : Wheel E m} (L : Step W V)

structure Sound : Prop where
  pass {D : Slice} {p : Nat.Primes} (hD : D ≤ .pri p) (h : NoP (W.X.pts ℚ) p) :
    Injective (L.Δ.s1 D) ∧
    ∀ x, (∃ y, L.Δ.s1 D y = x) ↔ (W.s ^ m).s1 D x = x
  stable (D : Slice) (hs : Surjective (L.Δ.onPts ℚ))
      (hn : ∀ x : W.X.pts ℚ, (n / m) • x = 0 → x = 0) :
    Injective (L.Δ.s1 D)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Step
