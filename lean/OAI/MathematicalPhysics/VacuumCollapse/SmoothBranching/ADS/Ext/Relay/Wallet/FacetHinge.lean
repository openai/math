module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastLow

/-!
# Criteria on sleeves

For basic guarantees on the score data, we'll work directly
with the generators of the scores: each layer provides sleeve
data (in some finitely many slots). Here are what we need on
each layer separately. See `Clasp` for the collective aims.
This doesn't deal with the `apron` field.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section

open Ultra ZoomCalc
open AxK Stage Silo
open Room (Pin)

variable [Request] [Design] [Forecast] [Block] [PiecerAll]

section
variable [Zoom]

/-! ## Width -/

/-- Clamp values, with some margin. -/
def shut (x : K) : K := max (-19) (min 19 x)

/-- A larger width requirement only on the far side, and
only at fixed viewer coordinate. -/
def jacket (b : Brochure) (r : Role) (x y : Pin) : Prop :=
  Price (b.slip.x * c 99) (y - x) ∨
  (y.1 = x.1 ∧
    Price (if r = .pole then b.slip.x * c 92 else awl b) (y.2 - x.2) ∧
    0.97 * b.hall.d ^ s 630 ≤ b.hall.level x.2 ∧
    0.97 * b.hall.d ^ s 630 ≤ b.hall.level y.2)

/-! ## Basic criteria -/

structure Visible (b : Brochure) (g : K → Glimpse K) : Prop where
  eye (v x) : (g v).eye x ∈ Set.Icc 0 1
  retreat (v x) : 0 < (g v).retreat x
  lifts_eye : Lifts (fun x : Pin => (g x.1).eye x.2)
  lifts_depth : Lifts (fun x : Pin => (g x.1).depth x.2)
  lifts_retreat : Lifts (fun x : Pin => (g x.1).retreat x.2)
  lifts_normal : Lifts (fun x : Pin => (g x.1).normal x.2)
  echo_eye {v w t} : Tick b v w t → ∀ x, (g w).eye (shiftT t x) = (g v).eye x
  echo_depth {v w t} : Tick b v w t → ∀ x, (g w).depth (shiftT t x) = (g v).depth x
  echo_retreat {v w t} : Tick b v w t → ∀ x, (g w).retreat (shiftT t x) = (g v).retreat x
  echo_normal {v w t} : Tick b v w t → ∀ x, (g w).normal (shiftT t x) = (g v).normal x

abbrev silk (r : Role) (b : Brochure) (i : ℕ) (v : K) :=
  (Piecer.piece r).sleeveK b.print (b.ledger v) i

/-- In rotation or reversal, allow interchange of some slots. -/
def cached (r : Role) (b : Brochure) (v : K) (x : KV 4) (z : K) : Prop :=
  ∃ j ∈ (Piecer.piece r).slots, (silk r b j v).val false x = z

structure Well (r : Role) (b : Brochure) (i : ℕ) : Prop where
  panel (P) : Visible b (fun v => (silk r b i v).panel P)
  lifts (a) : Lifts (fun x : Pin => (silk r b i x.1).val a x.2)
  link_panel {v} {l : Hy (Ledger ℝ)} : (b.ledger v).Link l → ∀ P,
    ((silk r b i v).panel P).Link (((Piecer.piece r).sleeveRaw b.print l i).panel P)
  link_val {v} {l : Hy (Ledger ℝ)} : (b.ledger v).Link l → ∀ a,
    Models ((silk r b i v).val a) (((Piecer.piece r).sleeveRaw b.print l i).val a)
  minor : r.rank < 6 → ∀ v P x, ((silk r b i v).panel P).eye x < 0.3
  pole : r = .pole → ∀ v x, b.hall.R x ≤ 0.112 → (silk r b i v).val false x ≤ -11
  echo {v w t} : Tick b v w t → ∀ a x,
    (silk r b i w).val a (shiftT t x) = (silk r b i v).val a x
  rot : r ≠ .pole → Still b → ∀ v z x,
    cached r b v x ((silk r b i v).val false (AxK.rot z x))
  rev : r ≠ .pole → Still b → ∀ v x,
    cached r b v x ((silk r b i v).val false (AxK.rev x))
  width {x y} : jacket b r x y → ∀ a,
    High 0 (shut ((silk r b i y.1).val a y.2) - shut ((silk r b i x.1).val a x.2))

end

/-! ## The guarantees of each layer -/

variable [Aperture] [Vista] [Bell] [Rider]

abbrev Key (r : Role) : Prop :=
  ∀ [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill},
    p.OK → s.OK p → ∀ i ∈ (Piecer.piece r).slots, Well r s.b i

class RimKey : Prop where well : Key .rim
class FlyKey : Prop where well : Key .fly
class ArcKey : Prop where well : Key .arc
class BridgeKey : Prop where well : Key .bridge
class MateKey : Prop where well : Key .mate
class WallKey : Prop where well : Key .wall
class PoleKey : Prop where well : Key .pole

class Keys : Prop where
  well (r) : Key r

theorem keys [RimKey] [FlyKey] [ArcKey] [BridgeKey] [MateKey] [WallKey] [PoleKey] : Keys where
  well
    | .rim => RimKey.well
    | .fly => FlyKey.well
    | .arc => ArcKey.well
    | .bridge => BridgeKey.well
    | .mate => MateKey.well
    | .wall => WallKey.well
    | .pole => PoleKey.well

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Wallet.keys

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet
