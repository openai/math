module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineOffice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Currency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor

/-!
# Credentials for one axial era

ADS D, particularly dann; F D.

The low vocabulary for the joint G/E solve at the *idle* age.
This setup serves two roles:

* certifying eras of the iteration with elementary annular waves;
* marking, including in the transition modes themselves, the annular edits.

In particular, we are doing large-vocabulary elimination **even for**
the earlier role. To tie back to a restricted elimination one should
check it on common waves.

Here are the credentials in the warm season and their variants for
activation. Warm concerns availability with special qualitative width,
not a different elimination.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open Engine Place

variable [Request] [Design] [Forecast]

/-- Range of depths where we expect clearance of the windowed seeds. -/
def Place.Book.Developed [Zoom] (b : Book) (X : K4) : Prop :=
  Fuzzy (1e-19 * b.dial.Ldiam) (b.ann.level X) ∧
    Fuzzy (b.ann.level X) (2 * b.dial.Hdiam)

variable [Size]

namespace Engine

/-- Whether the rig and its choices are honorable; the syntax of the
actual calibration is not needed here. -/
class Charter where
  stamp : ∀ [Zoom] (i : G.Issue), Slip → Office (.openSet i.y i.h) → Prop

namespace Office

def Honest [Charter] [Zoom] (i : G.Issue) (z : Slip) (o : Office (.openSet i.y i.h)) : Prop :=
  Charter.stamp i z o

variable [Zoom] {b : Book} (o : Office b)

/-- Seeds and waves, depending also on passive variables. -/
abbrev Seed (b : Book) := Air → MP (Fin (G.dim b.page))

/-- Honor every window (including clearance of zero in empty modes). -/
def Clear (s : Seed b) : Prop :=
  ∀ a k, o.plan.Has k → ∀ w ∈ o.plan.windows k, ∀ z ∈ w.S,
    b.Developed (w.chart z) → w.Clear z (Clock.mode (s a) k)

/-- Combine the elementary annular waves with transition waves. -/
def base (i : Seed b) : Seed b := i + o.baton

/-- Also adding markers. -/
def total (i s : Seed b) : Seed b := o.base i + s

/-- Prior metric as an input. -/
structure Enters (τ : Season) (g : Air → MF) : Prop where
  ready (a) : o.oracle.Ready .full a (g a)
  width : UniformZ o.oracle.w (Function.uncurry g)
  test : G.Wx.Test b.ann (o.climate τ) g

def receipt (s : Seed b) (a : Air) :=
  o.rig.receipt .full (s a) (fun _ => True)

def run (g : Air → MF) (s : Seed b) :=
  o.rig.solve .full .full (g, s)

variable [Socket]

def idle (τ : Season) :=
  o.house (Age.idle.showing o.toJar) τ

/-- Elementary annular seed. -/
structure Identity (i : Seed b) : Prop where
  wave : (o.idle .warm).Wave i
  moving : b.Moving i
  real (a θ x j k) : star (i a (θ, x) j k) = i a (θ, x) j k
  spectrum {a k} : CartInt k → Clock.mode (i a) k ≠ 0 → eh k ≠ 0 ∧ gh k = 0
  price : Price (b.f * b.page.v 233.47) i
  spot {a θ X} : i a (θ, X) ≠ 0 →
    b.dial.Admit b.ann 650 X ∧ Price (2 * b.d) (b.ann.level X)
  clear : o.Clear i

/-- Marker at the transition, qualitative regime (also complex). -/
structure Stamp (τ : Season) (s : Seed b) : Prop where
  wave : (o.idle τ).Wave s
  spectrum {a k} : CartInt k → Clock.mode (s a) k ≠ 0 → eh k = 0 ∧ chi k = 0
  buzz (a) : (o.rig.dock.buzz .wall).play (s a) = s a
  clear : o.Clear s
  spot {a θ X} : s a (θ, X) ≠ 0 → b.dial.Admit b.ann 800 X

/-- Marker at the transition, actual. -/
structure Mark (τ : Season) (s : Seed b) : Prop extends o.Stamp τ s where
  price : Price (b.f * b.page.v 233.74) s
  real (a θ x j k) : star (s a (θ, x) j k) = s a (θ, x) j k
  moving : b.Moving s

end Engine.Office
end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
