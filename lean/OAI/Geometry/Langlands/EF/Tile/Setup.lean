module

public import OAI.Geometry.Langlands.EF.CurrencyAPI
public import OAI.Geometry.Langlands.EF.Tile.TagAPI
public import OAI.Geometry.Langlands.EF.Compactor
public import OAI.Geometry.Langlands.EF.FS.FastSum

/-!
# Parameters and index sets for the tile expansion
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile

/-- Fixed structural parameters. -/
structure Fixed where
  k : ℕ
  Z : ℕ
  p : Currency.Param k Z
  compactor : Compactor

namespace Fixed

variable (c : Fixed)

/-- Families of paths. Each bin has regular and singleton paths. -/
abbrev Fam := BitVec c.p.B × Bool

def h (f : c.Fam) : ℕ := bif f.2 then c.p.H else 1

lemma valid (f : c.Fam) : c.p.Valid (c.h f) := by
  cases f with
  | mk a b =>
    cases b
    · exact .inr rfl
    · exact .inl rfl

instance (f : c.Fam) : NeZero (c.h f) where
  out := by
    rcases c.valid f with e | e <;> have := c.p.H_gt <;> omega

abbrev Step (f : c.Fam) := Fin (c.h f)
abbrev Col (f : c.Fam) := Fin (c.h f + 1)
abbrev Chunk := Fin (2 ^ c.p.b)

/-- Channels for Post. `none` = metadata; every other slot corresponds to
one chunk of a hub-to-column message, replicated over the address set. -/
abbrev Lane := Option (Σ f : c.Fam, c.Col f × c.Chunk)

-- We can pad Post's slot count very generously; it's a fixed constant.
def slots : ℕ := Nat.card c.Lane

def D := 1000 + c.k + c.Z + c.p.A + c.p.B + c.p.b + c.p.M +
  c.p.H + 2 ^ c.p.b + Nat.card c.Fam + c.slots + 2 ^ c.slots + c.compactor.c

lemma large : 1000 ≤ c.D := by unfold D; repeat apply Nat.le_add_right_of_le; try exact le_rfl

def tile (V : ℕ) : Param c.k c.Z V where
  A := c.p.A
  c := c.slots
  M := c.D ^ 200 * V
  δ := c.p.δ
  A_pos := c.p.A_pos
  δ_pos := c.p.δ_pos

end Fixed

/-- The hypotheses for one expansion. D fixed first, then V large.
After P and K, take u large and v = Vu. -/
structure Setup extends Fixed where
  V : ℕ
  Vlarge : toFixed.D ^ 200 ≤ V
  covers : 2 * (k : ℝ) * ((toFixed.D ^ 200 : ℕ) : ℝ) ≤ p.δ * V
  P : ℕ
  K : ℕ
  u : ℕ
  upos : 0 < u
  tight : 2 ^ (K + (V*u).log2) ≤ u ^ 2
  space : toFixed.D ^ 200 * u ^ 2 < 2 ^ u
  stage : p.Stage P K (V*u)

namespace Setup

open Currency.Param

variable (c : Setup)

-- reducible abbreviation so unification unpacks where needed.
abbrev v := c.V * c.u

lemma Vpos : 0 < c.V := by
  have := c.toFixed.large
  exact lt_of_lt_of_le (pow_pos (by omega) _) c.Vlarge

def m := 2 ^ c.u

lemma mpos : 0 < c.m := pow_pos (by decide) _

/-- Volume multiplier, the poly-log cost from currency. -/
def mult := (1 + c.K) * (1 + c.v.log2)^c.K

/-- Addresses. Used for both original endpoints and positions in columns;
we pad all columns to the full address set. -/
abbrev Addr := BitVec c.u

lemma card_addr : Nat.card c.Addr = c.m := by
  rw [Bits.card, width_bitVec]; rfl

/-- Padded path index. -/
abbrev Key := c.Fam × c.Addr

abbrev Token := c.p.Tok c.K c.v
abbrev PathJob (f : c.Fam) := c.p.Job c.K c.v (c.h f)
abbrev PathTok (f : c.Fam) := c.Step f → c.Token
abbrev Port := c.p.Port c.v
abbrev Msg := c.p.Msg c.v

abbrev Tokens := c.Addr → c.Token
abbrev Jobs := (z : c.Key) → c.PathJob z.1

abbrev Mask := c.Addr → Bool
abbrev Layers := (f : c.Fam) → c.Step f → c.Mask

abbrev Perm := Equiv.Perm c.Addr

abbrev Lbl := Label (2 * c.u)
abbrev Catalyst := BitVec ((c.tile c.V).cap c.u)
abbrev Tags := TagPins c.u (c.Z * c.v)
abbrev Pins := (Axis c.k → c.Catalyst) × c.Tags
abbrev Mail := Post c.u c.slots c.v

end Setup

end OAI.Geometry.Langlands.EF.Tile
