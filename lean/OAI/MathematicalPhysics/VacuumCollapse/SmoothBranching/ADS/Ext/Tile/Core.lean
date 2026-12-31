module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Rule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BTune
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs

/-!
# Thermal tile layer

See ADS breact, *Replacing a congruence by optical patches*
(Elimination on tiles). Here is the layer in the grammar calculation
which deals with the **tile clock**. This file gives vocabulary.

Recall the successive cuts from fast to slow (elimination order).
In a pen packet we cut across the hard axis, then mask, then tile.
In **building** the grammar we go in reverse; thus our job is to
freely introduce the eligible tile harmonics, and to explain what
can be done with these profiles in patch coordinates.

Reserve a bandwidth `L`. Our input grammar `V` is free of the
clock. We add tile harmonics, with inputs from `V`. The resulting
grammar `thermal` is in the same ambient shift profiles (no extra
variables); the new harmonics have an actual spatial carrier,
the result of applying the physical tile phase. We can recognize
membership using Fourier (`Frame`); importantly we don't need to
have joint liftability across harmonic index of synthetic data
like the carrier itself.

We give also the lift onto one wing in patch coordinates (`tilt`).
This is a **chart** lift, through the tile layer only (not through
the mask). The two kinds of grammar — the chart coefficient class
`Ret` and the physical tile-layer class — are closely related via
this lift. There's a possible loss in bandwidth when interconverting,
due to geometry: hence the ticket mechanism (see DSL).

The untiled case fits as a degeneration. We use a single tile phase
(strip case). Between the analysis on each wing and analysis of
the tile carrier alone (which can be active on an enlarged area),
we can keep mostly separate the geometry data actively used in
the pen and the mast data used for synthetic reasoning.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc DSL

variable [Zoom]

/-- Geometry across scenarios. -/
structure Scene (β ρ : Type) where
  gear : Stave.Gear
  stave : β → (ρ → K) → Stave K
  mast : β → (ρ → K) → Mast

variable {t : Tune} {σ β ρ : Type}
local notation "Sheets" => Sheet β t.key ρ

/-- The one-dimensional tile clock. -/
abbrev Dial := Clock (Fin 1)

/-- Nonzero frequencies allowed. -/
structure Small (L : ℝ) (k : Dial) : Prop where
  lattice : CartInt k
  ne : k ≠ 0
  price : Price (-L) k

/-- Profile of the tile shift alone. -/
def focus (p : t.Seat .pen) (Y : Sheets) (b : β) (z : Site t.key ρ) (s : Dial) : KC :=
  Y b (Function.update z.1 p.tile s, z.2)

/-- Mean in tile shift. -/
def mean (p : t.Seat .pen) (Y : Sheets) : Sheets :=
  fun b => Clocks.mean p.tile (Y b)

/-- Tile Fourier coefficient. -/
def coeff (p : t.Seat .pen) (Y : Sheets) (k : Dial) : Sheets :=
  fun b z => fourierCoeffZ (focus p Y b z) k

theorem coeff_zero (p : t.Seat .pen) (Y : Sheets) : coeff p Y 0 = mean p Y :=
  funext fun _ => funext fun _ => fourierCoeffZ_zero_index _

/-- Periodic in tile shifts. -/
def Cyclic (p : t.Seat .pen) (Y : Sheets) : Prop :=
  ∀ b z, PeriodicZ (focus p Y b z)

namespace Scene

variable (S : Scene β ρ) (p : t.Seat .pen)

/-- Tile dependence allowed by tiling status. -/
structure Wrap (Y : Sheets) : Prop where
  cyclic : Cyclic p Y
  skip : S.gear.tiled = false → ∀ b, Clocks.Skip p.tile (Y b)

/-- Pure carrier (spatial character times phase shift). -/
def carrier (k : Dial) : Sheets :=
  fun b z => (S.mast b z.2.1).tile (k 0) z.2.2 * waveZ k (z.1 p.tile)

/-- Supported afloat. -/
def Floats (C : Sheets) : Prop :=
  ∀ ⦃b z⦄, C b z ≠ 0 → (S.mast b z.2.1).Afloat z.2.2

def harmonic (L : ℝ) (V : Sheets → Prop) (Y : Sheets) : Prop :=
  ∃ k C, Small L k ∧ V C ∧ S.Floats C ∧ Y = C * S.carrier p k

/-- Grammar including the tile layer. -/
def thermal (L : ℝ) (V : Sheets → Prop) :=
  Hull (fun f => V f ∨ S.harmonic p L V f)

/-- Add the tile layer degree by degree. -/
def heat (L : ℝ) (G : Grammar σ β t.key ρ) : Grammar σ β t.key ρ :=
  fun d => S.thermal p L (G d)

/-! ## Tilted view -/

/-- Evaluation site from **affine** patch coordinates at strip offset `z`.
Replace the tile clock reading so as to be on this leaf. -/
def place (e : Bool) (b : β) (θ : Clocks t.key) (v : ρ → K)
    (z : K) (a : Coord K) : Site t.key ρ :=
  let w := (S.stave b v).wing e
  (Function.update θ p.tile (fun _ => Wing.sign e * (z - w.theta a.1)), v, w.hit z a)

/-- Pull onto one wing in patch coordinates at strip offset, using
the **slope** variable. Include a light marker, but don't crop the offset. -/
def tilt (e : Bool) (n : ℕ) (Y : Sheets) : β → Tent t.key ρ × K → KC :=
  fun b ζ =>
    let v := ζ.1.2.1
    let w := (S.stave b v).wing e
    let a := w.warp.unbend (ζ.1.2.2.2, ζ.2)
    flare n (w.chart.light a) * Y b (S.place p e b ζ.1.1 v ζ.1.2.2.1 a)

/-- Footprint ensuring the tilt view can see everything. -/
def Foot (e : Bool) (Y : Sheets) : Prop :=
  ∀ ⦃b z⦄, Y b z ≠ 0 → 3 / 4 ≤ ((S.stave b z.2.1).wing e).chart.pad z.2.2

/-- Wing palette with specified band. -/
def palette (e : Bool) (H : ℝ) : Palette β ρ where
  band := H
  rule b v := let w := (S.stave b v).wing e; ⟨w.chart, w.warp⟩

/-! ## Fourier frame -/

/-- Mode condition for nonconstant tile harmonics. -/
def Modes (L : ℝ) (V : Sheets → Prop) (Y : Sheets) : Prop :=
  ∀ ⦃k⦄, CartInt k → k ≠ 0 → coeff p Y k ≠ 0 →
    Price (-L) k ∧
      ∃ C, V C ∧ S.Floats C ∧
        ∀ b z, coeff p Y k b z = C b z * (S.mast b z.2.1).tile (k 0) z.2.2

/-- Tile argument on a disc at a fixed scenario and spectator. -/
structure Phase (b : β) (v : ρ → K) (x : K4) (w : ℝ) (f : K4 → K) : Prop where
  hol : Hol f (disc w x)
  dif (y) : y ∈ disc w x → ∀ h, difZ f y h = dotProduct ((S.stave b v).sail.freq y) h

/-- Fourier frame, with spectral criterion and spill/regularity facts. -/
structure Frame (entry L : ℝ) (V : Sheets → Prop) : Prop where
  decode (Y) :
    S.thermal p L V Y ↔
      Hull.Good Y ∧ Cyclic p Y ∧ V (mean p Y) ∧ S.Modes p L V Y
  wrap {Y} : S.thermal p L V Y → S.Wrap p Y
  base {C} : V C → S.Floats C → ∀ b, UniformZ entry (C b)
  spill {Y} : S.thermal p L V Y → S.Floats (Y - mean p Y)
  uniform {Y} : S.thermal p L V Y →
    ∀ b, UniformZ (2 * S.gear.pitch) ((Y - mean p Y) b)

  sail {b v x} : (S.mast b v).Afloat x →
    (S.stave b v).sail.flag x = 1 ∧ ∃ f, S.Phase b v x entry f
  afloat {b v x y} : y ∈ disc entry x → ((S.mast b v).Afloat y ↔ (S.mast b v).Afloat x)
  peel {Y} : S.thermal p L V Y →
    ∀ {k}, CartInt k → k ≠ 0 →
      ∀ {b v x w f}, entry ≤ w → S.Phase b v x w f → ∀ θ,
        Hol (fun y => KC.wave (-k 0 * f y) * coeff p Y k b (θ,v,y)) (disc w x)
  peeltime {Y} : S.thermal p L V Y →
    ∀ {b v x w f}, entry ≤ w → S.Phase b v x w f → ∀ θ t₀,
      Hol (fun y => focus p (Y - mean p Y) b (θ,v,y) (fun _ => t₀ - f y)) (disc w x)
  /-- Patch trajectory transfers an arc test to the thermal grammar.
  The offset cost concerns this composition only (not necessarily
  the whole width used in a tilted-view application). -/
  lease {e b} {v : K → ρ → K} {θ z a} : Arc v → Arc θ → Arc z → Arc a →
    (∀ s ∈ delta, Stave.Bright (((S.stave b (v s)).wing e).chart.light (a s))) →
    (∀ s ∈ delta, High (L + S.gear.offset) (z s - z 0)) →
    (∀ s ∈ delta, High (4 * S.gear.b) ((v s, a s) - (v 0, a 0))) →
    let site := fun s => S.place p e b (θ s) (v s) (z s) (a s)
    (∀ C, V C → Arc (fun s => C b (site s))) →
    ∀ Y, S.thermal p L V Y → Arc (fun s => Y b (site s))
  agree {a b : β × (ρ → K)} {x} :
    ((S.mast a.1 a.2).Afloat x → (S.mast b.1 b.2).Afloat x →
      ∀ k, S.gear.Freq k → (S.mast a.1 a.2).tile k x = (S.mast b.1 b.2).tile k x) →
    Agree V a b x → Agree (S.thermal p L V) a b x

end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tile
