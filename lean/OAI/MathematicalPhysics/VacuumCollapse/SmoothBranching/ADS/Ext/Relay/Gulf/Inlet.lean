module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Currency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Stern

/-!
# Slot obligations for the two layers reaching the mouth

* Motion data, sufficient to pay for preservation of footprints
  when the far movement tests need not apply, and to understand motion
  in relation to the short chords.
* Checks for paying end-tapers and combining reach with the short
  chords.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Silo D.Geo DSL

open Zinc
open Room (Pin)

variable [Request] [Design] [Forecast] [Block] [PiecerAll]

section
variable [Zoom]

/-! ## Tapers -/

/-- Buried in the short-chord pocket. -/
def buried (t : Brochure) (x : K4) : Prop :=
  0 ≤ t.hall.level x ∧ t.hall.level x ≤ 0.9 * t.slip.dial.Hdiam ∧
  t.slip.dial.Admit t.hall.ann 430 x

/-- Near end-tapers. -/
def Clinker (g : Coupon) (r : Role) : Prop :=
  ∀ ⦃a : Take⦄, a.role = r → a.plays → a.b = g.y → a.crop ≠ .lower →
    ∀ v e,
    let w := (a.stave v).wing e
    ∀ b, 0 < w.chart.light b → 0 < w.shine b.1 → 0 < w.canvas b → w.canvas b ≤ 0.94 →
      let x := w.chart.pos b
      (a.crop = .lite → Shoal g.y x) → ¬ far g.y.hall x →
        buried g.y x ∨
          ∃ X : Token, X.Valid ∧ X.rank < (r.rank.val : ℤ) ∧ 19 ≤ value g X false false (v,x)

/-! ## Activation -/

/-- A packet of either day, crop as used for acquisition. -/
def Rowing (g : Coupon) (r : Role) (a : Take) : Prop :=
  a.role = r ∧ a.plays ∧ ((a.b = g.y ∧ a.crop = .full) ∨ (a.b = g.z ∧ a.crop = .lite))

/-! ## Rim: cap packets -/

structure Banket (g : Coupon) : Prop where
  clinker : Clinker g .rim
  pull {a v e x x'} : g.pair → Rowing g .rim a → Swoop ((a.stave v).wing e) x x' →
    Pull g.y x x'
  edge {X : Token} : X.Valid → X.role = .rim →
    ∀ ⦃x x' : K4⦄, g.y.hall.level x ∈ shoulder g.y → g.y.hall.level x' ∈ shoulder g.y →
      Price (2 * g.y.slip.dialPrices.Δ) (x' - x) →
      ∀ ⦃v a⦄, a ∈ rates →
        AtLeast (value g X false false (v,x)) a → AtLeast (value g X false false (v,x')) a

/-! ## Fly: arcs -/

def flying (g : Coupon) (a : ℝ) (v : K) (x : K4) : Prop :=
  ∃ X : Token, X.Valid ∧ X.role = .fly ∧ AtLeast (value g X false false (v,x)) a

structure Slipstream (g : Coupon) : Prop where
  clinker : Clinker g .fly
  coast {a v e x x'} : g.pair → Rowing g .fly a → Swoop ((a.stave v).wing e) x x' →
    Coast g.y x x'
  gate {a x} (v) : a ∈ rates →
    g.y.hall.level x ∈ Set.Icc 0 (0.75 * g.y.slip.dial.Hdiam) →
    (flying g a v x → over g.y a x) ∧
    (over g.y a x → flying g a v x ∨ g.y.slip.dial.Admit g.y.hall.ann 430 x)
  belt (x : Pin) :
    g.y.hall.level x.2 ∈ Set.Icc (0.75 * g.y.slip.dial.Hdiam) (2 * collar g.y) →
      ∃ X : Token, X.Valid ∧ 19 ≤ value g X false false x ∧ X.rank ≤ 4

end

variable [Aperture] [Vista] [Bell] [Rider]

class Rimmouth : Prop where
  banket [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p → Banket e.coupon

class Flymouth : Prop where
  slipstream [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p → Slipstream e.coupon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf
