module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Buses
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Score

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

/-- Row format: high bits, growth factor `progress`, bases, directions, socket names. -/
structure Format (c : Scale) where
  n : ℕ
  high : n ≤ hi c
  progress : ℕ
  started : progress ≥ 1
  early : progress ≤ c.p
  B : Type
  [fin : Fintype B]
  [bus : Bus B]
  [pins : Finite (Pin B)]
  bases : Nat.card B ≤ progress * c.graphSize
  bus_size : width B ≤ progress * c.h ^ 2
  D : Alphabet
  dirs : Nat.card D.ty ≤ c.M
  J : Alphabet
  slots : Nat.card J.ty ≤ progress

attribute [instance] Format.fin Format.bus Format.pins
attribute [oom_hint] Format.high Format.started Format.early Format.bases
  Format.bus_size Format.dirs Format.slots

namespace Format

variable {c : Scale} (f : Format c)

/-- Per-position load bound. -/
@[oom_hint] def loadCap := f.progress * c.p ^ ⌜2001⌝

/-- Bits for encoding a gate. -/
@[oom_hint] def codeBits := f.progress * c.p ^ 20

/-- Lane. -/
@[oom_inline] abbrev X := Lane f.n (lo c)

/-- Public wiring in this format. -/
@[oom_inline] abbrev Graph := Frame f.D f.B f.X

/-- Exterior line routing in this format. -/
@[oom_inline] abbrev Lines := Press.Lines c.Outer f.B f.J f.n (lo c)

/-- Row in this format. -/
@[oom_inline] abbrev Row := Press.Row f.D f.B f.X f.J

end Format

variable {c : Scale}

/-- Layer's geometry instruction. `τ` is a large structural constant. -/
structure Turn (f : Format c) where
  τ : ℕ
  ample : τ ≥ ⌜1000000⌝
  small : τ ≤ c.M
  room : τ ^ ⌜100⌝ * f.progress ≤ c.p
  g : Shape
  sites : Nat.card g.S.ty ≤ τ
  edges : Nat.card g.A.ty ≤ τ
  copies : Nat.card g.R.ty ≤ τ
  hosts : Nat.card g.L.ty ≤ τ
  seats : Nat.card g.C.ty ≤ τ
  labels : Nat.card g.T.ty ≤ τ
  /-- New directions. -/
  D : Alphabet
  dirs : Nat.card D.ty ≤ c.M
  k : ℕ
  pack : 2 ^ k ≤ τ
  /-- Remaining high bits after splitting off `k` pack bits. -/
  h : ℕ
  eqn : f.n = h + k
  stencil : Stencil g k f.D D
  paths : Nat.card stencil.H.ty ≤ τ
  length (i) : (stencil.path i).length ≤ τ

attribute [oom_hint] Turn.ample Turn.small Turn.sites Turn.edges Turn.copies
  Turn.hosts Turn.seats Turn.labels Turn.dirs Turn.pack Turn.paths Turn.length

namespace Turn

variable {f : Format c} (t : Turn f)

@[oom_hint] lemma high : t.h ≤ f.n := by have := t.eqn; omega

@[oom_hint] lemma k_le : t.k ≤ t.τ := Nat.lt_two_pow_self.le.trans t.pack

/-- New lane. -/
@[oom_inline] abbrev Y := Lane t.h (lo c)

/-- Packed old lane. -/
@[oom_inline] abbrev Z := t.Y × Vec t.k

/-- Old row in packed coordinates. -/
@[oom_inline] abbrev Packed := Row f.D f.B t.Z f.J

/-- Box bases. -/
@[oom_inline] abbrev Boxes := BoxBase t.g f.B

/-- Cell bases. -/
@[oom_inline] abbrev Cells := CellBase t.g f.B

/-- Individual box. -/
@[oom_inline] abbrev Box := t.Boxes × t.Y

/-- Individual cell. -/
@[oom_inline] abbrev Cell := t.Cells × t.Y

/-- New socket names. -/
@[oom_inline] abbrev Slots := More t.g t.k f.J

/-- Pattern type for the move. -/
@[oom_inline] abbrev Pat := Pattern t.g t.k f.D t.D f.B t.Y

/-- Short-deck mixer index. -/
@[oom_inline] abbrev Index := Fin (Mix.rounds f.n t.k (lo c))

/-- Mixer by deck index. -/
def mix (i : t.Index) := Mix.deck t.eqn (lo c) i

/-- One step in growth accounting. -/
def next : Format c where
  n := t.h
  high := by oom
  progress := t.τ ^ ⌜100⌝ * f.progress
  started := by oom
  early := t.room
  B := t.Cells
  bases := by oom
  bus_size := by oom
  D := t.D
  dirs := t.dirs
  J := alphabet t.Slots
  slots := by
    change Nat.card t.Slots ≤ _
    oom

lemma progress_next : t.next.progress = t.τ ^ ⌜100⌝ * f.progress := rfl

end Turn

namespace Circuit

attribute [scoped oom_hint] Mix.rounds width_bit

@[oom_hint] lemma width_vec (n) : width (Vec n) = n := by
  unfold Vec; oom

end Circuit

/-- Cost envelope at a given grade of `p`-polynomial overhead. -/
@[oom_hint] def toll (c : Scale) (grade : ℕ) := c.E / c.H * 2 ^ (grade * c.dp)

end OAI.NumberTheory.HeckeWeil.Flats.Press
