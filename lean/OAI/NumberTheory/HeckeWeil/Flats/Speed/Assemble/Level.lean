module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.BoxSpec

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

/-- At a level:
* `d` is the remaining arity logarithm (`h` down to `s`).
* `t` ticks per block (increases by mergers).
* `G` ratio of Tag volume to rail socket bits per tip (also increasing).

Levels are independent of representations; `Stage` links two of them by one
merger step. -/
structure Level (c : Scale) where
  d : ℕ
  t : ℕ
  G : ℕ
  d_low : d ≥ c.s
  d_top : d ≤ c.h
  t_top : t ≤ c.T / c.H
  G_low : G ≥ c.s ^ ⌜140⌝
  G_top : G ≤ c.s ^ ⌜240⌝
  dBits : ℕ
  tBits : ℕ
  GBits : ℕ
  d_pow : d = 2 ^ dBits
  t_pow : t = 2 ^ tBits
  G_pow : G = 2 ^ GBits

namespace Level
attribute [oom_hint] d_low d_top t_top G_low G_top d_pow t_pow G_pow

variable {c : Scale} (l : Level c)

/-! Blocks at this level -/

@[oom_hint] def count := c.T / l.t
@[oom_inline] abbrev Block := Fin l.count
@[oom_inline] abbrev Time := Fin l.t

/-- `B`: bits per tip per block -/
@[oom_hint] def B := l.t * c.P

/-! Tag parameters -/

@[oom_hint] def n := 2 ^ l.d
@[oom_hint] def w := l.d * c.s ^ ⌜104⌝
@[oom_hint] def hop := l.n * l.w

/-- Per-block Tag volume. -/
@[oom_hint] def volume := l.G * l.B

/-- Total Tag volume. -/
@[oom_hint] def U := l.G * c.E

@[oom_hint] def calls := l.volume / l.hop

/-! Budgets. Local budgets multiply (per-Tag-bit budget) × (local volume),
except public knob bits are much smaller. -/

/-- Per-block guess bit budget -/
@[oom_hint] def mass := l.volume * c.r0 ^ ⌜10000000⌝

/-- Per-block gate budget -/
@[oom_hint] def cost := l.volume * c.s ^ 32

/-- Absolute exponent budget -/
@[oom_hint] def cap := c.r0 ^ ⌜100000000⌝ * l.U

/-- Global index bit budget -/
@[oom_hint] def bits := c.T ^ ⌜100⌝ * l.G

/-- Per-block knob bit budget -/
@[oom_hint] def knob := l.t * l.bits

/-- Global index evaluation gate budget -/
@[oom_hint] def admin := c.T ^ ⌜1000⌝ * l.G

@[oom_hint] theorem d_strong : l.d ≥ ⌜1000000000000000000⌝ * c.dT := by oom

end Level

/-- Merge fanout per stage (grids dealt to a bundle) -/
@[oom_hint] def fanout (c : Scale) := slots c ^ 4

/-- One descent stage -/
structure Stage (c : Scale) where
  src : Level c
  dst : Level c
  layout : Layout c
  Q : ℕ
  Q_eq : Q = layout.factor * radixExtra * src.G
  cells : ℕ
  cells_eq : cells = (2 * Q) ^ c.k
  cellsBits : ℕ
  cells_pow : cells = 2 ^ cellsBits
  stride : src.d = radixD c.M * dst.d
  merger : dst.t = fanout c * cells * src.t
  growth : dst.G = 2 ^ ⌜100⌝ * src.G

namespace Stage

attribute [oom_hint] Q_eq cells_pow stride merger growth

variable {c : Scale} (s : Stage c)

@[oom_hint] theorem cells_le : s.cells ≤ c.T := by oom [s.merger]

/-- Box dimensions: level lowered once -/
def focus : Focus c where
  d := s.dst.d
  b := s.dst.n
  w := s.dst.w
  v := 4 * s.src.w
  d_low := s.dst.d_low
  d_top := s.dst.d_top
  bits := s.dst.dBits
  binary := s.dst.d_pow
  b_eq := rfl
  w_eq := rfl
  v_eq := by oom

@[oom_hint] theorem focus_d : s.focus.d = s.dst.d := rfl
@[oom_hint] theorem focus_b : s.focus.b = s.dst.n := rfl
@[oom_hint] theorem focus_w : s.focus.w = s.dst.w := rfl
@[oom_hint] theorem focus_v : s.focus.v = 4 * s.src.w := rfl
@[oom_hint] theorem focus_hop : s.focus.hop = s.dst.hop := rfl

/-- Short calls per call after radix -/
@[oom_hint] def radSlots := radixSlots (radixD c.M) s.src.n s.dst.n

/-- A short call position (one cell) -/
@[oom_inline] abbrev Slot := Fin s.src.calls × Fin s.radSlots

/-- Cell's outgoing Tag slots -/
@[oom_inline] abbrev Wire := s.Slot × Fin (slots c)

/-- Grid positions (cells) -/
@[oom_inline] abbrev Pos := Fin c.k → Bool × Fin s.Q

lemma card_pos : Nat.card s.Pos = s.cells := by
  rw [s.cells_eq, Nat.card_fun, Nat.card_prod]
  simp

/-- Grid count, = bundle count × fanout -/
@[oom_hint] def grids := fanout c * s.dst.count

@[oom_inline] abbrev Grid := Fin s.grids

/-- Distant terminal length -/
@[oom_hint] def L := c.r ^ 10 * s.Q

@[oom_hint] theorem d_le : s.dst.d ≤ s.src.d := by oom

/-- Short call slots measured at destination width: volume multiplied by a constant -/
lemma short_volume :
    Nat.card s.Slot * s.dst.hop = radixExtra * s.src.volume := by oom

/-- Total catalyst bits per cell per tip -/
lemma catalyst_length :
    Nat.card s.Slot * s.layout.capacity s.focus = s.Q * s.src.B := by oom

end Stage
attribute [scoped oom_hint] Stage.card_pos

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
