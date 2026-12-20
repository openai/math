module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Contract
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Representation

/-!
# After substituting the catalyst boxes: cell specification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

namespace Stage
variable {c : Scale} (s : Stage c)

/-! Catalyst inputs for this cell: regrouped by bundles (of B bits).
This is the shape useful in splicing with rail inputs. -/

/-- Positions for B bits (time in block, page within tip, slot within page,
bit within chunk) -/
@[oom_inline] abbrev Mark :=
  s.src.Time × Fin (c.P / c.q / c.T) × Fin c.T × Fin c.q

@[oom_inline] abbrev Bundle := s.Mark → Bool
@[oom_inline] abbrev Ports := Tip c.k → Fin s.Q → s.Bundle

@[oom_inline] abbrev CellInput (r : Rep s.src) := Frame s.src r.key × s.Ports

/-- Original frame input at zero; catalyst bits on contact points -/
def cellView (r : Rep s.src) : View (Point c.k) (s.CellInput r) :=
  (View.atom 0 _).prod (s.layout.portView _)

/-! Scores, budgets, quotation -/

@[oom_inline] abbrev cellM := Nat.card s.Slot * boxScore s.focus
@[oom_inline] abbrev cellP := Nat.card s.Slot * slots c

@[oom_inline] abbrev CellScore := Score s.cellM s.cellP

@[oom_hint] def cellMass := 2 ^ 40 * s.src.mass
@[oom_hint] def cellCost := 2 ^ 40 * s.src.cost

@[oom_hint] def cellBase :=
  2 * s.layout.M * c.k * (s.Q * s.src.B) + 256 * (radixExtra * s.src.volume)

end Stage

/-- Substitution within a cell. Expands block value times catalyst identity.
As in `Box`: per-score quotation and implementation by guess-and-check
with destination-level queries; visits within room on contributing guesses. -/
structure Cell {c : Scale} (s : Stage c) (r : Rep s.src) where
  coeff : s.CellScore → s.CellInput r → ℚ
  contract (x) : Contract c s.cellMass id (fun k => coeff k x)
    (r.block x.1 * returnRail x.2)
  price (k) : Paid (s.cellView r) (coeff k) (s.cellBase + fee c s.dst.hop k)

  bank : Bank
  small : width bank.α ≤ s.cellMass
  run : s.CellScore × s.CellInput r × bank.α → Finish s.focus.b s.focus.w s.Wire
  gates : Gates run s.cellCost
  spec (k x) : coeff k x = ∑ u, weight (run (k, x, u))
  visited (k x u) : weight (run (k, x, u)) ≠ 0 → visits (run (k, x, u)) ≤ k.room.val

attribute [oom_hint] Cell.small
attribute [wire_rule] Cell.gates

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
