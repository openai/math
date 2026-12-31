module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Bill

/-!
# Exact vertical addition at full supplies
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator
class ExactAddAPI : Prop where
  add {p : ℕ} [Fact p.Prime] {N L : Type} [Nontrivial N] [Finite L]
    {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
    {Y Z : Signal p L} {t b : ℝ}
    (h : Supply c P K (0,t) Y b) (h' : Supply c P K (0,t) Z b)
    (ly : K.Live t Y) (lz : K.Live t Z) : Supply c P K (0,t) (Y+Z) b

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
