module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.PulseCall
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Slots
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Energy
public import OAI.NumberTheory.Langlands.RealizationPalette
public import OAI.NumberTheory.Langlands.PrimeDefs

/-!
# Static data on a frequency tape
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse


namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}


def voices (E : GField) : ℝ := Fintype.card E.G

lemma one_le_voices : 1 ≤ voices E := by
  unfold voices
  exact_mod_cast Fintype.card_pos

lemma voices_pos : 0 < voices E := lt_of_lt_of_le zero_lt_one one_le_voices

structure Bar where
  len : ℝ
  age : ℝ
  span : 0 < len
  thick : 0 < age

def Bar.mass (b : Bar) (E : GField) := b.age * b.len / voices E

-- Using explicit GField throughout to help inference
def Bar.tile (b : Bar) (x : ℝ) (g : E.G) : Profile E.G :=
  .colored x (x + b.len) {g} b.age

def fee (f : Profile E.G) : ℝ := (Price.energy E f.signal).toReal

lemma fee_nn (f : Profile E.G) : 0 ≤ fee f := ENNReal.toReal_nonneg

structure Fees (E : GField) : Prop where
  add {f g : Profile E.G} : f.Step → g.Step → fee (f + g) ≤ 2 * (fee f + fee g)
  smul {f : Profile E.G} (c : NNReal) : f.Step → fee (c • f) = (c : ℝ)^2 * fee f
  spread (l : ℝ) : ∃ M > 0, ∀ b : Bar, b.len = l →
    ∀ (x : ℝ) (g : E.G), fee (b.tile x g) ≤ M * b.age ^ 2 * exp x

/-- One nonzero turn. -/
structure Contact (v : FinPlace E) (j : ℤ)
    (b : Bar) (x : ℝ) (g : E.G) (c : Bar) (y : ℝ) (h : E.G) (D : ℝ) : Prop where
  ordinary : v.ramIdx ℚ = 1
  narrow : b.len ≤ logPrime v.p
  ne : j ≠ 0
  frob : h = g * (v.arFrob ℚ)^j
  left : y ≤ x + j * logPrime v.p
  right : x + j * logPrime v.p + b.len ≤ y + c.len
  thicker : b.age ≤ c.age
  width : D ≤ (c.age - b.age) * exp x * logPrime v.p * min 1 (exp (j * logPrime v.p))

structure Deck (B : Base) (E : GField) where
  w : ℝ
  X : B.R.Bundle
  slot : Profile E.G → X.Cut

abbrev pl (B : Base) (v : FinPlace E) := (B.pal E).place v

abbrev spec (B : Base) (v : FinPlace E) := (pl B v).canSpec

namespace Deck
variable (D : Deck B E)

structure Fits (f : Profile E.G) : Prop where
  step : f.Step
  lt : f.mass < D.w

def room (f : Profile E.G) := D.w - f.mass

def anchor (f : Profile E.G) (x : ℝ) := f.moment - D.room f * exp x

class Static : Prop extends Price.IsSlots D.X 1 D.w D.slot where
  fees : Fees E
  width : 1 ≤ D.w
  rational {f} : D.Fits f → D.X.Rational (D.slot f)
  price {f} : D.Fits f → -D.X.rd (D.slot f) = D.room f * f.moment + fee f
  aperture {v j b x g c y h d} :
    Contact v j b x g c y h d →
    ∀ {f}, (f + b.tile x g).mass ≤ D.w → (f + c.tile y h).mass ≤ D.w →
    ∀ {p q}, q-p ≤ d →
    (spec B v).sp p q D.X (D.slot (f + b.tile x g)) ≤
    (spec B v).sp p q D.X (D.slot (f + c.tile y h))

def smear (b : Bar) := 2 * D.w * (b.len + (exp b.len - 1)) + 4 * b.age

/-- Static key assertions: residual positive-part bound and individual
short tile grade flutter bound, both at any step base. -/
class Sound : Prop extends D.Static where
  residual {f} : D.Fits f → D.X.cc (D.slot f) ⊤ f.moment ≤ fee f
  monoGrade {b : Bar} {f x g} :
    D.Fits f → D.Fits (f + b.tile x g) → b.len ≤ 1 →
    D.X.cc (D.slot f) (D.slot (f + b.tile x g)) (D.anchor f x) +
    D.X.put (D.slot f) (D.slot (f + b.tile x g)) (D.anchor f x)
      ≤ 4 * fee f + fee (f + b.tile x g) + b.mass E * (D.smear b * exp x)

end Deck
end Dub

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
