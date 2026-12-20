module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Cell
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Advance

/-!
# Contract of a spliced grid
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

variable {c : Scale}

namespace Stage
variable (s : Stage c)

@[oom_inline] abbrev Descriptor := s.Pos → s.CellScore
@[oom_inline] abbrev GridInput (r : Rep s.src) := s.Pos → Frame s.src r.key
@[oom_inline] abbrev GridWire := s.Pos × s.Wire

@[oom_hint] def gridMass := 2 ^ ⌜60⌝ * s.cells * s.src.mass
@[oom_hint] def gridCost := 2 ^ ⌜60⌝ * s.cells * s.src.cost
@[oom_hint] def gridBase :=
  (2 * c.k * (s.cells * s.src.B)) * s.L +
    512 * radixExtra * (s.cells * s.src.volume)

def terminal (t : Tip c.k) : Point c.k := (s.L : ℝ) • pole t

def farView (π : c.Partition) : View (Point c.k) (c.Tick → c.Socket) :=
  (c.socketView π).map (fun y => (s.L : ℝ) • y)

end Stage

/-- Grid substitution. Returns product of block values; no catalysts needed.
Price quote uses commands for these blocks: given these and fixing settings,
we price a coefficient as a function of socket inputs present at far terminals. -/
structure Spliced (π : c.Partition) (s : Stage c) (r : Rep s.src) where
  coeff : s.Descriptor → s.GridInput r → ℚ
  contract (y) : Contract c s.gridMass aggregate (fun d => coeff d y)
    (∏ a, r.block (y a))
  price (d) (cmd : s.Pos → Command s.src r.key) (z) : Paid (s.farView π)
    (fun x => coeff d (fun a => (cmd a).frame (populate z x)))
    (s.gridBase + fee c s.dst.hop (aggregate d))

  bank : Bank
  small : width bank.α ≤ s.gridMass
  run : s.Descriptor × s.GridInput r × bank.α → Finish s.focus.b s.focus.w s.GridWire
  gates : Gates run s.gridCost
  spec (d y) : coeff d y = ∑ u, weight (run (d, y, u))
  visited (d y u) : weight (run (d, y, u)) ≠ 0 →
    visits (run (d, y, u)) ≤ (aggregate d).room.val

attribute [oom_hint] Spliced.small
attribute [wire_rule] Spliced.gates

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
