module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirShell

/-!
# Kite notes: single triangular tents for positive digits
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Air

open Real Set Filter
open scoped Topology
open Measurements Digit

def Wave.Kite {r : Range} (w : Wave r) : Prop :=
  (∃ c d k : ℝ, 0 ≤ k ∧ ∀ t, w.h t = max 0 (d - k * |t - c|)) ∧
    ∃ a b, r.lo < a ∧ b < r.hi ∧ Function.support w.h ⊆ Icc a b

def Updraft : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
    {U : DShell p D} {B : ℝ}, IsShell U → 0 ≤ B → BetweenOn 0 B U (-logP p) 0 →
      ∃ r : Range, r.Octave p ∧ r.base = 0 ∧
        ∃ xs : ℕ → List (Note p D Unit r),
          (∀ n, ∀ x ∈ xs n, x.w.Kite) ∧
          Tendsto (fun n => (physical p D).dSq (lattice (xs n) ()) U) atTop (𝓝 0)

end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

