module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Deck

/-!
# Sweep closing rule
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse


namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}


/-- Availability of the energy-zero profile, in step form. -/
structure Wick (E : GField) where
  base : ℝ → ℝ
  cont : Continuous base
  pos : ∀ x, 0 < base x
  mass : ∫ x, base x = 1
  moment : ∫ x, exp x * base x = 1
  approx (c : Set ℝ) (hc : IsCompact c) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : Profile E.G, f.Step ∧ f.mass = 1 ∧ f.moment ≤ 1 + ε ∧ fee f ≤ ε ∧
      ∀ x ∈ c, ∀ g, base x - ε ≤ f (Multiplicative.ofAdd x,g)
  shift (f : Profile E.G) (a : TimeGroup E.G) : fee (f.left a) = exp a.1.toAdd * fee f

structure Cap (n S : ℝ) (f : Profile E.G) : Prop where
  step : f.Step
  mass : f.mass ≤ n - 1
  moment : f.moment ≤ n * S

def ceiling (n S : ℝ) := (5*n/2 + 4096)*S

open Classical in
def bid (n S : ℝ) (R : ℝ → ℝ) (g : E.G) (x : ℝ) :=
  (2*n - 256)*S + (n/2 - 256)*exp (log S + x) +
  if g = 1 then R x else 0

/- Gains: if greater than `ceiling` on a portfolio consuming one unit,
arbitrage. -/
structure Floors (E : GField) (n S : ℝ) (R : ℝ → ℝ)
    (gain : Profile E.G → Profile E.G → ℝ → Prop) : Prop where
  fees : Fees E
  big : 1024 ≤ n
  pos : 0 < S
  cont : Continuous R
  nn (x : ℝ) : 0 ≤ R x
  mono {f h x y} : gain f h x → y ≤ x → gain f h y
  trans {f g h x y} : gain f g x → gain g h y → gain f h (x+y)
  refl : gain 0 0 0
  skip {f h} : Cap n S f → Cap n S h → f ≤ h → gain f h (-fee f)
  reach {f t} : Cap n S f → f.mass = n-1 → fee f ≤ S →
    gain 0 f t → t ≤ (n-1)*ceiling n S
  tile : ∃ d > 0, ∀ l : ℝ, 0 < l → l < d → ∀ (g : E.G) (x : ℝ),
    ∃ A > 0, ∀ b : Bar, b.len = l → b.age < A →
      ∀ {f : Profile E.G}, Cap n S f → Cap n S (f + b.tile (log S + x) g) →
      gain f (f + b.tile (log S + x) g) (b.mass E * bid n S R g x - 3 * fee f)

def SweepAPI (E : GField) :=
  ∃ K > 0, ∀ {n S R gain}, Floors E n S R gain → ∫ x : unitInterval, R x ≤ K * S

end Dub
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
