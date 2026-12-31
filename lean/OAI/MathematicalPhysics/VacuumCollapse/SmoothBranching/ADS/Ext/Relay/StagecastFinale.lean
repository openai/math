module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWarm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastAwake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEmber

/-!
# Pose obligations for the glide layer

Two sharp families:
* `openWake`: depth-sensitive motion in pocket coordinates;
* `openQuiet`: through the quiet-zone probe test at initialization.

In the first we will not need crossings with other layers
on the same probe. In the second only the rim layer can meet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo
open Room.Zones

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- Direction moves little along the probe at a lit
encounter (working with stamps for which we have already
done the individual pose checks). -/
def Gentle (t : Toll) (c : Costume K) (x : K → K4) : Prop :=
  ∃ τ, Spark.Charged t.wide false c x τ ∧
    ∀ i ⦃a⦄, Spark.Place c.gear c.short (c.half i) x (τ i) a →
      Spark.Lit (c.half i) a →
        Spark.Moves (100*t.cap) (fun u => (c.shot i u).dir (a u))

def openWake (b : Brochure) (t : Toll) (v : K → Passport.Sky) (x : K → K4) : Prop :=
  Wake b t (fun u => (v u, x u)) ∧ Arc x ∧
    Tabs.Solid Tabs.arc (fun u => Passport.base b.nom (v u) (x u))

def openQuiet (b : Brochure) (v : K → K) (x : K → K4) : Prop :=
  (fun u => (v u, x u)) ∈ (hush b.hall b.slip).quiet (Wage.quiet b.slip.year 0) ∧
    Tabs.Solid Tabs.arc (fun u => b.nom (v u) (x u))

/-- Individual pose checks with extra for annulus crossings. -/
def Cloaked (t : Toll) (c : Costume K) (x : K → K4) : Prop :=
  ∃ σ, Spark.Charged t.wide false c x σ ∧ Lined c x σ

/-- Transport through quiet probe families. -/
def Take.Heat (a : Take) (t : Toll) : Prop :=
  ∀ ⦃H⦄, 0 ≤ H → H ≤ t.wide →
    ∀ q, Wage.quiet a.b.slip.year 0 ≤ q → ∀ e,
      Boost ((hush a.b.hall a.b.slip).series q (Wage.step a.b.slip.year)) H
        (fun v => Tabs.ruling ((a.stave v).wing e))

/-- Extra requirements for glide arc pencils.
In particular, pairs within this layer, including
the pose checks. Also the paired check for the quiet
probe against a rim pencil already known to be gentle. -/
structure Finale (p : Province) : Prop where
  token ⦃s : Stagebill⦄ : s.OK p →
    ∀ ⦃a : Take⦄ ⦃t⦄, a.role = .fly → a.At s t → ∀ e,
      Passport.Token t (Passport.ruling (a.booth t).stave e)
  wake ⦃s : Stagebill⦄ : s.OK p →
    ∀ ⦃a : Take⦄ ⦃t⦄, a.role = .fly → a.At s t → ∀ v x, openWake a.b t v x →
      Cloaked t ((a.booth t).pull v) x
  quiet ⦃s : Stagebill⦄ : s.OK p → warm s →
    ∀ ⦃a : Take⦄ ⦃t⦄, a.role = .fly → a.At s t → ∀ v x, openQuiet a.b v x →
      Cloaked t ((a.costume t).pull v) x
  heat ⦃s : Stagebill⦄ : s.OK p → warm s →
    ∀ ⦃a : Take⦄ ⦃t⦄, a.role = .fly → a.At s t → a.Heat t

  duets ⦃g : Ensemble⦄ : g.OK p →
    ∀ ⦃d a d' b t⦄, Versus g d a d' b → a.role = .fly → b.role = .fly →
      a.At (g.day d) t → b.At (g.day d') t →
        ∀ i : Bool, ∃ B,
          a.Duet b t i B ∧
          (∀ v x, openWake a.b t v x → openWake b.b t v x →
             Spark.Double t.wide ((a.booth t).pull v) ((b.booth t).pull v) i
               (B.pull (fun u => v u 2)) x) ∧
          (d = d' → warm (g.day d) → ∀ v x, openQuiet a.b v x →
             Spark.Double t.wide ((a.costume t).pull v) ((b.costume t).pull v) i (B.pull v) x)
  rim ⦃s : Stagebill⦄ : s.OK p → warm s →
    ∀ ⦃a b : Take⦄ ⦃t⦄, a.role = .fly → b.role = .rim →
      a.At s t → b.At s t → a.crop = b.crop → a.short = b.short →
        ∀ v x, openQuiet a.b v x → Gentle t ((b.costume t).pull v) x →
          ∀ i, Spark.Double t.wide ((a.costume t).pull v) ((b.costume t).pull v) i .clear x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
