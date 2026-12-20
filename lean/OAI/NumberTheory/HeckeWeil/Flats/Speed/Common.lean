module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Run
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Twin

/-! Shared speed parameters. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

@[oom_hint] def radixD (M : ℕ) := 2 ^ (⌜10000⌝ * M - 1)

/-- Interface lengths at one height:
b short arity, d its log, w child width, v incoming width (4 times parent). -/
structure Focus (c : Scale) where
  d : ℕ
  b : ℕ
  w : ℕ
  v : ℕ
  d_low : d ≥ c.s
  d_top : d ≤ c.h
  bits : ℕ
  binary : d = 2 ^ bits
  b_eq : b = 2 ^ d
  w_eq : w = d * c.s ^ ⌜104⌝
  v_eq : v = 4 * (radixD c.M * w)

attribute [oom_hint] Focus.d_low Focus.d_top Focus.b_eq Focus.w_eq Focus.v_eq

/-- Geometry layout numbers: contact radius M, catalyst multiplier factor. -/
structure Layout (c : Scale) where
  M : ℕ
  factor : ℕ
  M_pos : M ≥ 1
  M_le : M ≤ c.r0
  factor_pos : factor ≥ 1
  factor_le : factor ≤ c.r0
  bits : ℕ
  binary : factor = 2 ^ bits

attribute [oom_hint] Layout.M_pos Layout.M_le Layout.factor_pos Layout.factor_le

attribute [oom_hint] Layout.binary Focus.binary

variable {c : Scale}

/-- One recursive call worth of volume; b words of width w. -/
@[oom_hint] def Focus.hop (f : Focus c) := f.b * f.w

@[oom_hint] def Layout.capacity (l : Layout c) (f : Focus c) := l.factor * f.hop

@[oom_hint] def slots (c : Scale) := c.r0 ^ ⌜100000⌝

@[oom_hint] def boxGuess (f : Focus c) := f.hop * c.r0 ^ ⌜1000000⌝

@[oom_hint] def boxCost (f : Focus c) := f.hop * c.s ^ 8

@[oom_hint] def boxScore (f : Focus c) := f.hop * c.s

@[oom_hint] def toll (c : Scale) := c.r0

/-- Public summary; m bounds counters and absolute exponent;
p bounds slots allowed. -/
@[ext] structure Score (m p : ℕ) where
  exp : Signed m
  room : Fin (p + 1)
  log : Bool → Bool → Fin (m + 1)

section
variable (m p : ℕ)
derive_bus Score m p
instance : Fintype (Score m p) := .ofFinite _
end

@[wire_rule] def Score.meter {m p : ℕ} (s : Score m p) : Meter :=
  fun i j => (s.log i j).val

def ticks (t : Meter) := ∑ i, ∑ j, t i j

@[oom_inline] abbrev BoxScore (f : Focus c) := Score (boxScore f) (slots c)

end OAI.NumberTheory.HeckeWeil.Flats.Speed
