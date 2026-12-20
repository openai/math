module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Level

/-!
# Invariant: representation by a public sum of block products
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

variable {c : Scale}

@[oom_inline] abbrev Tape (c : Scale) := c.Tick → c.Input

/-- An instruction for single block -/
@[ext] structure Command (l : Level c) (key : Bank) where
  knob : key.α
  read : l.Time → c.Tick

/-- A ticket for a weighted block product -/
@[ext] structure Ticket (l : Level c) (key : Bank) where
  ok : Bool
  exp : Signed l.cap
  cmd : l.Block → Command l key

section
variable (l : Level c) (key : Bank)
derive_bus Command l key
derive_bus Ticket l key
end

/-- Block input type -/
@[oom_inline] abbrev Frame (l : Level c) (key : Bank) :=
  key.α × (l.Time → c.Input)

def Command.frame {l : Level c} {key : Bank}
    (p : Command l key) (x : Tape c) : Frame l key :=
  (p.knob, fun i => x (p.read i))

/-- Two-level representation with size budgets from `Level`:
* public part generates tickets from indices
* block hardware gets knob and tick data, computes by guess sum
  and Tag calls -/
structure Rep (l : Level c) where
  index : Bank
  key : Bank
  bank : Bank
  small : width index.α ≤ l.bits
  size_key : width key.α ≤ l.knob
  size_bank : width bank.α ≤ l.mass
  issue : index.α → Ticket l key
  gates_issue : Gates issue l.admin
  /-- Block circuit function per guess, producing sign and queries -/
  run : Frame l key × bank.α → Finish l.n l.w (Fin l.calls)
  gates : Gates run l.cost

attribute [wire_rule] Rep.gates_issue Rep.gates
attribute [oom_hint] Rep.small Rep.size_key Rep.size_bank

variable {l : Level c} (r : Rep l)

/-- Value at one block -/
def Rep.block (y : Frame l r.key) : ℚ :=
  ∑ u, weight (r.run (y, u))

/-- Ticket summand (dyadic weight × product of block values; or zero) -/
def Rep.term (p : Ticket l r.key) (x : Tape c) : ℚ :=
  if p.ok then 2 ^ p.exp.val * ∏ b, r.block ((p.cmd b).frame x)
  else 0

/-- Represented function, summing over public indices -/
def Rep.eval (x : Tape c) : ℚ :=
  ∑ i, r.term (r.issue i) x

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
