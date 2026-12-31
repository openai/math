module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Band
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Slide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Screen

/-!
# Chambers for station solves

See ADS `rell`, `rattach`. Select motion tests through these regions,
stable under the corresponding rates and wave closures:

* `polar`: polar caps;
* `upper`: over the screen or near it, also including the polar caps;
* `lower`: through a score band on a polar cap in early renewal.

Also `Brochure.twin`, `Brochure.treat`: score bands used for
through-wall propagation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Relay Room.Zones

section
variable [Request] [Design] [Forecast] [Zoom]
namespace Silo.Brochure

abbrev atlas [Loom] (b : Brochure) (v : K) := Loom.atlasK b.print (b.ledger v)

def twin [Loom] (b : Brochure) (v : K) (a : ℝ) : Set (KV 4) :=
  {x | capped ((b.atlas v).twin x) a}

def treat [Facia] (b : Brochure) (v : K) (a : ℝ) : Set (KV 4) :=
  {x | capped (Facia.treatK b.print (b.ledger v) x) a}

end Silo.Brochure
end

namespace Room.CapStage
open AxK

section
variable [Zoom]

def belt (a : ℝ) (x : KV 4) : Prop := capped |srad x - 3| a

def lat (p : K) (x : KV 4) : K := (1 - (sdir x 2)^2) / p^2

def hood (p : K) (a : ℝ) (x : KV 4) : Prop := capped (lat p x) (a^2)

/-- Larger cap for comparing loads. -/
def floorCap (p : K) : Set (KV 4) :=
  {x | belt 0.387 x ∧ hood p 0.622 x}

end

section
variable [Request] [Design] [Block] [Zoom]

def polarAt (σ p : K) : Chamber :=
  ⟨{x | belt 0.385 x ∧ hood p 0.625 x}, ⟨σ, s 275⟩⟩

def upperAt (σ p : K) (z : KV 4 → K) : Chamber :=
  ⟨{x | belt 0.385 x ∧ (hood p 0.625 x ∨ Price (s 265) (max (-z x) 0))},
    ⟨σ, T.sVal + s 267⟩⟩

def lower (σ p : K) (twin : Set (KV 4)) : Chamber :=
  ⟨{x | belt 0.385 x ∧ hood p 0.615 x ∧ x ∈ twin},
    ⟨σ, T.sVal + s 289⟩⟩

/-- Larger zone for comparing loads. -/
def loftAt (p : K) (z : KV 4 → K) : Set (KV 4) :=
  {x | belt 0.387 x ∧ (hood p 0.636 x ∨ Price (s 263) (max (-z x) 0))}

end

open Station
variable [Request] [Design] [Block]

abbrev polar (p : K) : Chamber := polarAt T.sZ p

abbrev upper (b : Band) : Chamber := upperAt T.sZ b.p b.z

abbrev loft (b : Band) := loftAt b.p b.z

variable [Forecast]

/-- Motion mileage in quiet tests. -/
def fee (i : ℕ) : ℝ :=
  openingYear.x / openingYear.menu.v 243.95 + i * (openingYear.x / openingYear.menu.v 244.3)

def WD (b : Band) (z : Hush) (i : ℕ) : Roger :=
  (polar b.p).probes ∪ (upper b).probes ∪ z.quiet (fee i)

end Room.CapStage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
