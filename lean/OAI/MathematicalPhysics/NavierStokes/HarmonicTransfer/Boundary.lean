module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField.Trig
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Surface
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Common
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FieldAndPacketColumns
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CellCaps
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# The end jumps and vacuum in the short-time iteration

Short evolutions of Paper II A16. Reference meridian in the laboratory frame.

Conventions (inspired by Paper II A14.4):
* Jumps are outer minus inner. Volume flux is per meridian coordinate
  and angle. We represent flux as a pair `(d0,d1)`, meaning
  `d0 + ∂x (R d1)`.
* The end jump iteration variable tracks jumps of *changes* from a
  frozen vacuum. Thus both potential jump and the two fields describing
  the flux jump vanish at first.
* Air is stored as actual fields throughout the collar.
* We work in physical variables even in the iterations. To extract
  angular packets we preserve an angular trigonometric closure.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ThroughLayer

open Analysis.AsymptoticField Set FiberEquations
open scoped FastPack

variable [Scale]

/-! ## Regions -/

section

/-- Time, meridian and angle. -/
abbrev Face := (𝓡 × 𝓡) × 𝓡
abbrev Face.et : Face := ((1, 0), 0)
abbrev Face.ex : Face := ((0, 1), 0)
abbrev Face.ea : Face := (0, 1)

namespace Segment
variable (s : Segment)

/-- Horizontal tiles for vacuum (including air and jumps) and, with
a smaller cap, for the layer histories. -/
abbrev skin : Tile Face := s.slab.prod zTile

/-- Width predicate for finer resolution. Give it its own name/constructor;
this distinguishes the two tiles readily, to keep definitionally-equal domain
comparisons inexpensive. -/
structure Fine (d : 𝓡) : Prop where
  width : ‖d‖ ≤ ‖physK‖⁻¹

abbrev flimsyTime : Tile 𝓡 where
  dom := s.tile.dom
  cap := {d | Fine d}
  nonempty := s.tile.nonempty
  cap_mem := Filter.mem_of_superset physAxis.cap_mem (fun _ h => ⟨h⟩)
  step _ _ hx hv := s.tile.physTime.step hx hv.width

abbrev flimsyAxis : Tile 𝓡 where
  dom := univ
  cap := {d | Fine d}
  nonempty := univ_nonempty
  cap_mem := Filter.mem_of_superset physAxis.cap_mem (fun _ h => ⟨h⟩)
  step _ _ _ _ _ _ := trivial

abbrev flimsy : Tile Face := (s.flimsyTime.prod flimsyAxis).prod flimsyAxis

abbrev column := Column.fld s.skin Face.et Face.ex Face.ea
abbrev weakColumn := Column.fld s.flimsy Face.et Face.ex Face.ea

theorem same_dom : s.flimsy.dom = s.skin.dom := rfl

theorem skin_mem {x} : x ∈ s.skin.dom ↔ x.1.1 ∈ s.tile.dom :=
  ⟨fun h => h.1.1, fun h => ⟨⟨h, trivial⟩, trivial⟩⟩

theorem flimsy_mem {x} : x ∈ s.flimsy.dom ↔ x.1.1 ∈ s.tile.dom := s.skin_mem

theorem flimsy_cap {x} : x ∈ s.flimsy.cap ↔
    ‖x.1.1‖ ≤ ‖physK‖⁻¹ ∧ ‖x.1.2‖ ≤ ‖physK‖⁻¹ ∧ ‖x.2‖ ≤ ‖physK‖⁻¹ :=
  ⟨fun v => ⟨v.1.1.width, v.1.2.width, v.2.width⟩,
    fun v => ⟨⟨⟨v.1⟩, ⟨v.2.1⟩⟩, ⟨v.2.2⟩⟩⟩

theorem flimsy_le : s.flimsy.cap ⊆ s.skin.cap :=
  fun _ v => ⟨⟨le_trans v.1.1.width physK_le, le_trans v.1.2.width physK_le⟩,
    le_trans v.2.width physK_le⟩

def weaken : TrigonometricField s.skin →L[𝓒] TrigonometricField s.flimsy :=
    TrigonometricField.restrict s.same_dom.subset s.flimsy_le

def weakenSky : TrigonometricField s.skin.sky →L[𝓒] TrigonometricField s.flimsy.sky :=
  TrigonometricField.restrict (prod_mono s.same_dom.subset (Subset.refl _))
    (prod_mono s.flimsy_le (Subset.refl _))

abbrev weakenAir (a : Air (TrigonometricField s.skin.sky)) := a.via s.weakenSky

@[reducible] instance : CellCap s.flimsy := preCap _

instance (priority := high) flimsy_fits {s : Segment}
    [Params] [FarApart] : EmissionCurve.Fits s.flimsy where
  z_cap h := le_trans h.1.2.width (by tfast)

end Segment

variable [EmissionCurve]

abbrev bar := cbar EmissionCurve.per

/- Regions expressed by valuation distance, including transition margins.
We use `Mid` and `Ends` to give the two descriptions of the layer on an
overlapping pair covering the whole reference meridian. For estimates we
also use wider regions `Core` and `Far`. -/

def Mid (x : 𝓡) : Prop := ‖bar x‖ ≤ scalePowerNorm 0.1
def Ends (x : 𝓡) : Prop := scalePowerNorm 0.1 ≤ ‖bar x‖
def Belt (x : 𝓡) : Prop := Mid x ∧ Ends x

def Core (x : 𝓡) : Prop := ‖bar x‖ ≤ scalePowerNorm 0.105
def Far (x : 𝓡) : Prop := scalePowerNorm 0.097 ≤ ‖bar x‖
def Valley (x : 𝓡) : Prop := Core x ∧ Far x

/-- Smooth step on the meridian on scale `r`; zero near, one far away. -/
def iris (r x : 𝓡) := 1 - cgate (-|r|) |r| (|r| / 2) (bar x)

namespace Segment
variable (s : Segment)

/-- Meridian cutoff of width `r`, centered at `a`. -/
def mask (r a : 𝓡) : TrigonometricField s.skin :=
    TrigonometricField.build s.skin fun x => iris r (x.1.2 - a)

/-- Switch for combining solutions and their potential jumps. -/
def switch := s.mask (ns 0.1) 0

/-- The portion over an axial predicate such as `Core`. -/
def zone (p : 𝓡 → Prop) := {x | x ∈ s.skin.dom ∧ p x.1.2}

open Classical in
/-- Axial rates for the end solver. The two sides can be asymmetric even at
long distances in the wake estimates; track that distinction only in the
overlap valley, where we need to feed the fields back into a cylinder. -/
def farFreq (t x : 𝓡) : ℝ :=
  if s.Focusing t then ‖B‖ / max ‖t‖ ‖P‖
  else if Valley x ∧ bar x < 0 then ‖B‖ / ‖P‖
  else ‖emissionTimescale‖ / ‖P‖

def farDirs (x : Face) : Set Face :=
  {v | ‖v.1.1‖ ≤ (s.tFreq x.1.1)⁻¹ ∧ ‖v.1.2‖ ≤ (s.farFreq x.1.1 x.1.2)⁻¹ ∧ ‖v.2‖ ≤ ‖K‖⁻¹}

end Segment

end

/-! ## Vacuum and jump data -/

section

variable {V : Type} {V₀ : ℕ → Type} [Model V V₀]
  [NormedAddCommGroup V] [NormedSpace 𝓡 V]
  [Frame V] [EmissionCurve] {b : Segment → Tile V}

/-- Real fields, periodic in meridian coordinate and trigonometric
in the angular direction `e`, agreeing on the overlap of segments. -/
structure Chord (e : V) (f : ∀ s, TrigonometricField (b s)) : Prop where
  real : ∀ s, star (f s) = f s
  periodic : ∀ s, (f s).ZPeriodic EmissionCurve.per
  sync : ∀ x ∈ (b .full).dom, Early (Frame.t x) → f .pre x = f .full x
  trig : ∀ s, (f s).Trig e

end

abbrev Line := ∀ s : Segment, TrigonometricField s.skin

/-- End patch data for the Schwarz solve. -/
abbrev EchoEnd := Line × Line × Line

abbrev EchoEnd.j (e : EchoEnd) := e.1
abbrev EchoEnd.d0 (e : EchoEnd) := e.2.1
abbrev EchoEnd.d1 (e : EchoEnd) := e.2.2

namespace Segment

variable (s : Segment)

abbrev surface [EmissionCurve] := EmissionCurve.surface s.skin
abbrev weakSurface [EmissionCurve] := EmissionCurve.surface s.flimsy
abbrev Sky := Air (TrigonometricField s.skin.sky)
abbrev Atmosphere := Side → s.Sky

end Segment

abbrev Sky := ∀ s : Segment, s.Sky
abbrev Atmosphere := ∀ s : Segment, s.Atmosphere

variable [EmissionCurve]

def EchoEnd.d (e : EchoEnd) (s : Segment) :=
  e.d0 s + TrigonometricField.pd Face.ex (s.surface.R * e.d1 s)

structure Line.Fits (l : Line) (M : ℝ) : Prop extends Chord Face.ea l where
  blank : ∀ (s : Segment) x, x ∈ s.skin.dom → Overlap x.1.1 → l s x = 0
  small : ∀ (s : Segment) x, x ∈ s.skin.dom → JetBound (s.farDirs x) (l s) x M

structure EchoEnd.Fits (e : EchoEnd) (M : ℝ) : Prop where
  j : e.j.Fits M
  d0 : e.d0.Fits M
  d1 : e.d1.Fits M

abbrev EchoEnd.Valid (e : EchoEnd) := e.Fits (cost (-1.78))

def endBox : Set EchoEnd := {e | e.Valid}

namespace Segment

variable (s : Segment)

/-- Sky potential trace and normal flux on the reference meridian. -/
def pot (a : s.Sky) := s.column.tr a.φ
def flux (a : s.Sky) := s.column.tr (s.column.fluxH s.surface a.v)
def jumpP (a : s.Atmosphere) := s.pot (a .outer) - s.pot (a .inner)
def jumpF (a : s.Atmosphere) := s.flux (a .outer) - s.flux (a .inner)

/-- Estimates with the indicated horizontal rates. -/
def OnSky (region : Set Face) (D : Face → Set Face)
    (f : TrigonometricField s.skin.sky) (M : ℝ) : Prop :=
  ∀ x ∈ region, ∀ h ∈ Column.heightTile.dom,
    JetBound (D x ×ˢ Column.heightTile.cap) f (x, h) M

/-- Estimate in the collar with far-field horizontal rates. -/
def SkySmall (region : Set Face) (f : TrigonometricField s.skin.sky) (M : ℝ) : Prop :=
  s.OnSky region s.farDirs f M

/-- Velocity estimate in far field (`Far` includes a margin). -/
structure WindBound (a : s.Sky) (M : ℝ) : Prop where
  r : s.SkySmall (s.zone Far) a.v.r M
  z : s.SkySmall (s.zone Far) a.v.z M
  ang : s.SkySmall (s.zone Far) a.v.a M

end Segment

/-- Chord requirement componentwise. -/
structure PairedChord (a : Sky) : Prop where
  φ : Chord (Face.ea, 0) fun s => (a s).φ
  r : Chord (Face.ea, 0) fun s => (a s).v.r
  z : Chord (Face.ea, 0) fun s => (a s).v.z
  ang : Chord (Face.ea, 0) fun s => (a s).v.a

/-- Collar vacuum to be used for end evolution. -/
structure AtmosphereOK (a : Atmosphere) : Prop where
  vac (s : Segment) (i) : s.column.Vacuum s.skin.dom s.surface (a s i)
  chord (i) : PairedChord fun s => a s i
  small (s : Segment) (i) : s.WindBound (a s i) (cost (-1.7))

namespace Segment
variable (s : Segment)

/-- Matching conditions expected at a fixed point of the jump iteration.
`old` is the frozen vacuum, `cyl` the one describing the central cylinder
in reference coordinates, `all` the actual global vacuum. -/
structure Coupled (e : EchoEnd) (old cyl all : s.Atmosphere) : Prop where
  core : s.column.AirEq (s.zone Mid) (cyl .inner) (all .inner)
  jp : s.jumpP all =
    (1 - s.switch) * s.jumpP cyl + s.switch * (s.jumpP old + e.j s)
  jf : s.jumpF all =
    (1 - s.switch) * s.jumpF cyl + s.switch * (s.jumpF old + e.d s)

end Segment
end HarmonicTransfer.ThroughLayer

namespace HarmonicTransfer.FastPack
open Analysis.AsymptoticField ThroughLayer

variable [Scale]

fast_instances EchoEnd [NormedAddCommGroup]
@[reducible] scoped instance (priority := high) :
    @NormedSpace 𝓡 EchoEnd _ NormedAddCommGroup.toSeminormedAddCommGroup := inferInstance

fast_instances Atmosphere [NormedAddCommGroup]
@[reducible] scoped instance (priority := high) :
    @NormedSpace 𝓡 Atmosphere _ NormedAddCommGroup.toSeminormedAddCommGroup := inferInstance

end HarmonicTransfer.FastPack

end

end OAI.MathematicalPhysics.NavierStokes
