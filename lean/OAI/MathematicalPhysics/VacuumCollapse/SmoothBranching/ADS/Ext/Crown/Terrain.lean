module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Calendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterSoil
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveReindex

/-!
# Staged solves: terrain

Licensing a family of annual stages under common geometry tolls.
Carries data at arbitrary scenarios, including free dependence on
spectator variables. No optical probe conditions yet.

* `Terrain.palette` fixes the bandwidths for motion in effective operations.
  They are staggered at a scale much finer than the geometry allowance.
* `Terrain.Firm` covers individual geometry and all relevant interactions
  between the packets, given a supply of ground coefficients.
* `Terrain.Aura` covers finer conditions for repeated moves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Counter DSL Stave ZoomCalc

variable [Request] [Design] [Forecast]
variable {p : Plan}

/-- Palette bandwidth at a pen. -/
def Plan.Leaf.band (i : p.Leaf) (t : Toll) : ℝ :=
  match i.stand with
  | .ahead => t.hFast i.cell
  | .now => t.hSlow i.cell

variable [Zoom]

structure Aux (β ρ : Type) where
  port : K
  tiled : Bool
  mast : β × (ρ → K) → Mast

structure Scene (β ρ : Type) where
  leaflet : Leaflet K
  lobby : β × (ρ → K) → Lobby K
  aux : Year.Cell → Aux β ρ

variable {β ρ : Type}

abbrev Scene.stage (s : Scene β ρ) (b : β × (ρ → K)) : Stage K :=
  ⟨s.leaflet, s.lobby b⟩

def Scene.soil (s : Scene β ρ) (a : Year.Cell) : Soil β ρ where
  stave b := (s.lobby b).stave a
  base b := (s.lobby b).base
  mast := (s.aux a).mast
  port := (s.aux a).port
  tiled := (s.aux a).tiled

structure Terrain (p : Plan) (β ρ : Type) where
  scene : Stand → Scene β ρ
  guest : Fin p.cameo.colors → β → (ρ → K) → Ruling

namespace Terrain

variable (e : Terrain p β ρ)

abbrev stage (b : β × (ρ → K)) (i : p.Leaf) := (e.scene i.stand).stage b
abbrev leaflet (i : p.Leaf) := (e.scene i.stand).leaflet
abbrev soil (i : p.Leaf) := (e.scene i.stand).soil i.cell

def palette (t : Toll) : p.tune.Color → Palette β ρ :=
  p.colorCases (fun _ => _)
    (fun i => (e.soil i).palette (i.band t))
    (fun j => ⟨t.hGuest, e.guest j⟩)

@[simp] theorem palette_pen (t : Toll) (i : p.Leaf) (b : Bool) :
    e.palette t (i.seat.wing b) = (e.soil i).palette (i.band t) b := by
  rw [palette, Plan.colorCases_pen]

@[simp] theorem palette_guest (t : Toll) (j : Fin p.cameo.colors) :
    e.palette t (p.guestColor j) = ⟨t.hGuest, e.guest j⟩ := by
  rw [palette, Plan.colorCases_guest]

variable (m : Mileage) (t : Toll) (A : Ground β ρ → Prop)

abbrev gear (i : p.Leaf) := (e.soil i).gear t (i.year m) (e.leaflet i) i.cell

structure Firm : Prop where
  leaflet (i) : (e.leaflet i).Good (i.year m)
  soil (i) : (e.soil i).Firm t (i.year m) (e.leaflet i) i.cell A
  guest (j) : Anchor t A (e.guest j)
  against (i : p.Leaf) (c : p.tune.Color) : c.packet < i.seat.packet →
    (e.soil i).Against t (i.year m) (e.leaflet i) i.cell A (e.palette t c)

structure Aura : Prop where
  soil (i) : (e.soil i).Aura t
  guest (j) : t.Token (e.guest j)

variable {e m t A}

theorem Aura.token (h : e.Aura t) (c : p.tune.Color) : t.Token (e.palette t c).rule := by
  cases c using p.colorCases with
  | pen i b => rw [palette_pen]; exact h.soil i b
  | guest j => rw [palette_guest]; exact h.guest j

theorem Firm.mono {B : Ground β ρ → Prop} (h : e.Firm m t A) (hab : ∀ f, A f → B f) :
    e.Firm m t B where
  leaflet := h.leaflet
  soil i := { h.soil i with
    stocked := (h.soil i).stocked.mono hab
    installed := fun b => ((h.soil i).installed b).mono hab }
  guest j := ⟨(h.guest j).quality, (h.guest j).installed.mono hab⟩
  against i c hc := Stave.Against.mono (h.against i c hc) hab

end Terrain

/-! ### Freeing guards

To invoke a broad terminal we often don't need to insist on any
movement guard. Since the guards don't affect the snapshot
recipe, we can conduct the analysis on modified terrain. The
following are defined so all fields other than the guards are
definitionally unchanged even without resolving the flag.
-/

def relaxWarp (r : Bool) (w : Warp K) : Warp K :=
  { w with
    plus := if r then fun _ => 1 else w.plus
    minus := if r then fun _ => 1 else w.minus }

def relaxStave (r : Bool) (s : Stave K) : Stave K :=
  { s with wing e := { s.wing e with warp := relaxWarp r (s.wing e).warp } }

omit [Request] [Design] [Forecast] in
theorem relaxStave_true (s : Stave K) : relaxStave true s = s.free := rfl

def Scene.relax (s : Scene β ρ) (r : Bool) : Scene β ρ :=
  { s with lobby b := { s.lobby b with stave a := relaxStave r ((s.lobby b).stave a) } }

def Terrain.relax (e : Terrain p β ρ) (r : Bool) : Terrain p β ρ :=
  { e with scene s := (e.scene s).relax r }

theorem Terrain.relax_false (e : Terrain p β ρ) : e.relax false = e := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
