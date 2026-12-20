module
public import OAI.NumberTheory.HeckeWeil.Flats.FeedbackSpec

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

@[oom_inline] abbrev Tip (k : ℕ) := Bool × Fin k

namespace Scale

variable (c : Scale)

/-- Page split across terminal tips. -/
abbrev Partition := c.Page ≃ Tip c.k × Fin (c.P / c.q / c.T)

def partition : c.Partition :=
  Fintype.equivOfCardEq (by oom)

@[oom_inline] abbrev Tick := Fin c.T
@[oom_inline] abbrev Input := c.Setting × c.Socket

@[oom_hint] def fastPublic := c.T ^ ⌜100000⌝
@[oom_hint] def fastExp := c.E * c.s ^ ⌜300⌝
@[oom_hint] def fastCost := c.fastExp / c.H

@[ext] structure FastInst (b : ℕ) where
  exponent : Signed c.fastExp
  code : Fin c.H → Bits b
  read : Fin c.H → Fin (c.T / c.H) → c.Tick

section
variable (b : ℕ)
derive_bus FastInst c b
instance : Fintype (c.FastInst b) := .ofFinite _
end

/-- A low-cost representation of a function of worker settings and socket bits,
with no Tag calls.

Small public controller given `a` bits. The controller can reject (zero contribution);
otherwise it gives an exponent and, per lane, a short code and a list of ticks.
Each lane does a checks-and-guesses computation using that code and those ticks'
settings and socket bits. Multiply results over lanes and weight by a power of two.
Sum over all controller bit strings. See `Fast.eval`. -/
structure Fast where
  a : ℕ
  b : ℕ
  a_le : a ≤ c.fastPublic
  b_le : b ≤ c.fastPublic
  inst : Bits a → Option (c.FastInst b)
  gates : Gates inst c.fastPublic
  localSum : Bits b × (Fin (c.T / c.H) → c.Input) → ℚ
  cheap : Checks localSum c.fastCost c.fastCost

attribute [oom_hint] Fast.a_le Fast.b_le

variable {c : Scale}

def Fast.eval (f : c.Fast) (x : c.Tick → c.Input) : ℚ :=
  ∑ u, (f.inst u).elim 0 (fun p =>
    2 ^ p.exponent.val * ∏ i, f.localSum (p.code i, x ∘ p.read i))

end Scale
end OAI.NumberTheory.HeckeWeil.Flats
