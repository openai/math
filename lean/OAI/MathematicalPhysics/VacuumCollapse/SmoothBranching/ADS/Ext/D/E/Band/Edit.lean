module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pin.Pivot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Forge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear

/-!
# Edits for axial acquisition

ADS dann; F.D. Updating an authoritative record. We change the gauge
and held coordinates, or pass to a shadow record that hasn't paid the
late activations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Engine Place

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom]
variable {b : Book} (o : Office b)

def pedal : Pedal :=
  fun d f a => Pin.pull o.a (d a) (f a)

def edit (t : Ret) (l r : Load) (Y X : Page b) : Page b :=
  Forge.turn o (pedal o) t l r Y X

abbrev update (t : Ret) := edit o t .full .full

def shadow (Y : Page b) := edit o .wall .second .bare Y 0

def restore (Y : Page b) := edit o .wall .bare .second Y 0

def Clean (s : Air → MP (Knobs b)) : Prop :=
  ∀ a, Assay.Pure o.rig.dock (fund o.a) (s a)

def Checked (p : ℝ) (f : Air → MP (Knobs b)) : Prop :=
  ∀ a, Assay.Valid o.rig.dock (fund o.a) p (f a)

def Heard (p : ℝ) (f₀ f : Air → MP (Knobs b)) : Prop :=
  ∀ a, Assay.Heard o.rig.dock (fund o.a) p (f₀ a) (f a)

def Tested (f : Bass) : Prop :=
  ∀ a, ∀ x ∈ fund o.a, (((Pin.frame o.a).ful x).test (f a x)) = 0

def Pinned (d : Bass) : Prop :=
  ∀ a, ∀ x ∈ fund o.a, Pin.Normal o.a (d a) x

variable (z : Slip)

abbrev high := 9.66 * z.year.P 2

def Proviso : Prop :=
  ∀ a g, o.oracle.Ready .full a g → ∀ p,
    Raw.PriceOn (fund o.a) p (o.oracle.serve .full a g) →
    Raw.PriceOn (fund o.a) (min (high z) (p + z.x)) (Raw.div g (o.oracle.serve .full a g))

/-- Validity profile through the auction. -/
structure Valid (Y₀ : Page b) (e : Age) (Y : Page b) : Prop extends Legal o e Y where
  funds : Price (opening b) (Y - Y₀)
  hit : Checked o (high z) (out o .full Y).F
  bare : Tested o ((out o .full Y).eff - (out o .full Y₀).eff)
  touch : Within (jamb o.a) (Y - Y₀)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
