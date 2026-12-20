module
public import OAI.NumberTheory.EllipticRank.Gate.Stage
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Chart
public import OAI.NumberTheory.EllipticRank.Gems.Catalog
public import OAI.NumberTheory.RankCircuits.DeskTheory.Kit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Gems
open scoped NumberField

namespace Stage
variable (t : Stage) (r : Shard)

/-- Normalized entropy unit. -/
def E := t.n * Nat.card (t.RowLabel r) * t.W

/-- Price unit. -/
def Z := t.E r * t.n

theorem n_pos : 0 < (t.n : ℝ) := by cash [t.n_large]

theorem E_pos : 0 < t.E r :=
  mul_pos (mul_pos t.n_pos (Nat.cast_pos.mpr Nat.card_pos)) t.W_pos

theorem Z_pos : 0 < t.Z r := mul_pos (t.E_pos r) t.n_pos

end Stage

/-- Stage inputs plus arithmetic pressure setup with axes and clock. -/
structure Theater extends Stage where
  K : Type
  [field : Field K]
  [num : NumberField K]
  [gal : IsGalois ℚ K]
  scene : Scene
  C : Config.Costs scene K
  kit : Kit C
  frame : Chart scene (Housing.Axis d)
  retain : Finset (FinPlace K)
  wt_le : retain.card * wt K ≤ I.l

attribute [instance] Theater.field Theater.num Theater.gal

namespace Theater
variable (t : Theater)

abbrev clock : Gems.Clock where
  V := t.retain
  wt _ := wt t.K
  hot v := ports t.scene (some v.val)

abbrev P := t.kit.setup

abbrev mode : Option t.clock.V → Option (FinPlace t.K)
  | none => none
  | some v => some v.val

abbrev toTest {Ω : Type} : (v : Option t.clock.V) → Flow.Test (t.clock.ports v) Ω →
    Flow.Test (ports t.scene (t.mode v)) Ω
  | none => id
  | some _ => id

/-- Passage from normalized to raw depth. -/
abbrev raw (d : ℝ) := d * t.n

end Theater
