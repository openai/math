module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastLow

/-!
# Motion tests for wings

ADS relay geometry; positions along a single parameter
path. Through a region of visibility (not necessarily
on a lit wing), we can test a path of lifts using:

* `Snug`: lens motion test, plus a few fields not inside
  the lens mechanism;
* `Hazy`: further marker arc requirements.

No arc requirement here on the lifts themselves
(e.g. when simply testing equality under a shift).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open DSL Stave ZoomCalc Lens

variable [Zoom]

structure Snug (r : Gear) (f : K → Shot K) (a : K → Coord K) : Prop
    extends Shot.Along r f a where
  plus : Arc (fun t => (f t).plus (a t))
  minus : Arc (fun t => (f t).minus (a t))
  shine : Arc (fun t => (f t).shine (a t).1)
  canvas : Arc (fun t => (f t).canvas (a t))
  hinge : Arc (fun t => (f t).hinge (a t))
  mesh : Bright ((f 0).chart.light (a 0)) → Arc (fun t => (f t).mesh (a t).1)
  meshDet : Bright ((f 0).chart.light (a 0)) → Steady (fun t => ((f t).mesh (a t).1).det)
  fine : Bright ((f 0).chart.light (a 0)) → ∀ d, Arc (fun t => difZ (f t).fine (a t).1 d)

structure Hazy (r : Gear) (f : K → Half K) (short : Bool) (a : K → Coord K) : Prop
    extends Snug r (fun t => (f t).shot) a where
  fires : ∀ t ∈ delta, Bright ((f t).haze short (a t))
  haze : Arc (fun t => (f t).haze short (a t))
  light : Arc (fun t => (f t).light (a t))
  mark : Arc (fun t => (f t).mark short (a t))

/-- Package for testing passages, one stave at a
time, including the pricing and the choice of markers.
The family parameter might be just for a single test. -/
structure Costume (V : Type) where
  gear : Gear
  nom : V → Cloth K
  short : Bool
  half : Bool → V → Half K
  h : ℝ

variable {V V' : Type}

def Costume.stave (c : Costume V) (v : V) : Stave K :=
  Half.stave c.gear.tiled (fun e => c.half e v)

def Costume.mast (c : Costume V) (v : V) : Mast :=
  Half.mast c.gear.tiled c.short (fun e => c.half e v)

def Costume.shot (c : Costume V) (e : Bool) (v : V) : Shot K :=
  (c.half e v).shot

def Costume.pull (c : Costume V) (p : V' → V) : Costume V' :=
  { c with nom := c.nom ∘ p, half := fun e => c.half e ∘ p }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
