module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.WardenRepair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Store
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferDefs

/-!
# Checkpoint test on recovered fields

For passage from one year to another we test raw reconstructed fields.
To get low drift control even for late years we test through order six,
using a fixed background tolerance with a little allowance for growth.
Other tests are cheaper value tests: comparison of the two fields
(nomination vs. bed) and comparison of bed with the quiet repair
(including on the quiet side).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open Stage
open scoped Matrix.Norms.Elementwise

variable [Request] [Design] [Forecast] [Block]

/-- Raw counterpart to `Hall.err`. -/
def allowance (h : Hall ℝ) : ℝ :=
  h.d ^ (if h.lane = .main then s 650 else s 560)

/-- Test region, allowing for period reduction. -/
def window (y : Almanac ℝ) (x : Fin 4 → ℝ) : Prop :=
  ∀ i, |x i| ≤ 10 + 2 * Real.pi / y.time.inherited

/-- Drift test for a single metric field. -/
def TinyDrift (y : Almanac ℝ) (v g : Cloth ℝ) (ε : ℝ) : Prop :=
  ∀ x, window y x → ∀ n : Fin 7, ∀ hs : Fin n.val → Fin 4 → ℝ,
    (∀ j i, |hs j i| ≤ 1) → ∀ i k,
    |iteratedFDeriv ℝ n.val (fun y => g y - v y) x hs i k| ≤ ε

def TestGap (y : Almanac ℝ) (n : Menu → ℕ) (ℓ : (Fin 4 → ℝ) → ℝ) (g f : Cloth ℝ) : Prop :=
  ∀ x, window y x → ℓ x ≤ 200000 * (y.X ^ 10)⁻¹ →
    ∀ i j, |g x i j - f x i j| ≤ (y.X ^ (n y.page))⁻¹

/-- Comparing reference, nominal and bed. -/
structure Stencil (y : Almanac ℝ) (h : Hall ℝ) (v nom g : Cloth ℝ) : Prop where
  driftNom : TinyDrift y v nom (allowance h / 2)
  drift : TinyDrift y v g (allowance h / 4 - y.X⁻¹)
  pair : TestGap y (fun p => p.v 223) (fun _ => 0) g nom
  warm : TestGap y (fun p => p.ratio * p.v 227.5) h.level g (repair h.ann v)

variable [Bell] [AlmanacTables] [Aperture] [Vista] [Archive] [Home]

/-- The checkpoint contribution. -/
def test (p : Input) (_ state : Bus) : Prop :=
  Stencil p.almanac p.hall p.venue (Archive.nominal p state) (Home.bed p state)

stage_check test

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
