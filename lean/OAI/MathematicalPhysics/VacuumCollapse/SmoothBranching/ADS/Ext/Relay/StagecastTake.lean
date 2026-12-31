module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastChorus

/-!
# Taking a single cell of the relay

Accessors to the pieces (`Take`); pricing and testing a cell.

See `Costume.Fit` (`Stagecast.Ward`) for the geometric criterion
used here. Cf. `Harmony`: this file mostly stays in the pieces
rather than the whole ensemble.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Silo Stave

variable [Request] [Design] [Forecast] [Zoom]

/-- Which pencil and at which parameters. -/
structure Take where
  role : Role
  color : Year.Color
  crop : Crop
  short : Bool
  b : Brochure

def Take.cell (a : Take) : Year.Cell :=
  a.role.cell a.color

variable [PiecerAll]

namespace Take
variable (a : Take)

/-- Actually one of the cells? -/
def plays : Prop :=
  a.color ∈ (Piecer.piece a.role).colors

def half (e : Bool) (v : K) : Half K :=
  ((Piecer.piece a.role).deckK a.b.print (a.b.ledger v) a.color).half a.crop e

def band (v : K) : K4 → K :=
  ((Piecer.piece a.role).deckK a.b.print (a.b.ledger v) a.color).band a.crop

def stave (v : K) : Stave K :=
  Half.stave a.role.tiled (fun e => a.half e v)

def mast (v : K) : Mast :=
  Half.mast a.role.tiled a.short (fun e => a.half e v)

/-- Pricing, in the fee schedule `t`. -/
def gear (t : Toll) : Gear :=
  t.gear a.b.slip.year a.b.slip.leaflet a.cell (a.half false 0).port a.role.tiled

def costume (t : Toll) : Costume K where
  gear := a.gear t
  nom := a.b.nom
  short := a.short
  half := a.half
  h := cleared (a.gear t)

/-- Wavelength. -/
def tau : K :=
  a.b.slip.leaflet.tau a.cell

/-- Basic requirements on a single stave. -/
structure Solo (t : Toll) : Prop where
  fit : (a.costume t).Fit a.band
  sharp : a.role ≠ .fly → (a.costume t).Sharp
  tau (e v) : (a.half e v).tau = a.tau
  half {v} {l : Hy (Ledger ℝ)} : (a.b.ledger v).Link l →
    ∀ e, (a.half e v).Render
      (((Piecer.piece a.role).deckRaw a.b.print l a.color).half a.crop e)
  band {v} {l : Hy (Ledger ℝ)} : (a.b.ledger v).Link l →
    Models (a.band v) (((Piecer.piece a.role).deckRaw a.b.print l a.color).band a.crop)

end Take

/-! ## In one of our years -/

section
variable [Block] [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar]

/-- Admissible on this bill. -/
structure Take.At (a : Take) (s : Stagebill) (t : Toll) : Prop where
  plays : a.plays
  eq : a.b = s.b
  roomy : Roomy t s.i a.b.slip s.w a.crop a.role.rank

/-- Solo requirements on a layer. -/
def Role.Runs (r : Role) : Prop :=
  ∀ ⦃p : Province⦄, p.OK →
    ∀ ⦃s : Stagebill⦄, s.OK p →
    ∀ ⦃a : Take⦄, a.role = r →
    ∀ ⦃t : Toll⦄, a.At s t → a.Solo t

end

/-! ## Across layers -/

variable [Press] [Head] [Harmony]

theorem Take.in_cells (a : Take) : a.cell ∈ Press.cells a.crop ↔ a.plays := by
  rw [Harmony.cells]
  exact cell_listed_iff

namespace Take
variable (a : Take) (v : K)

theorem press_stave :
    Press.staveK a.b.print (a.b.ledger v) a.crop a.cell = a.stave v :=
  Harmony.staveK ..

theorem press_band :
    Press.bandK a.b.print (a.b.ledger v) a.crop a.cell = a.band v :=
  Harmony.bandK ..

theorem head_mast :
    Head.mast a.b.print (a.b.ledger v) a.crop a.short a.cell = a.mast v :=
  Harmony.mast ..

end Take

theorem take_exists (b : Brochure) (k : Crop) (short : Bool) {x : Year.Cell}
    (hx : x ∈ Press.cells k) :
    ∃ a : Take, a.plays ∧ a.b = b ∧ a.crop = k ∧ a.short = short ∧ x = a.cell := by
  rw [Harmony.cells, listed_iff] at hx
  obtain ⟨r,c,h,rfl⟩ := hx
  exact ⟨⟨r,c,k,short,b⟩,h,rfl,rfl,rfl,rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
