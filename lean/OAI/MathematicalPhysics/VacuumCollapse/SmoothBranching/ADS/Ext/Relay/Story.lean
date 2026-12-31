module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAlmanac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveCore

/-!
# The relay of pencils: data for staging

ADS, especially rgeo (relay geometry), rattach and roptic
(exposure and sharper estimates).

For the main lane we stage many generations (years) of wave
pencils filling out an exterior test region. After some short layers
at an annulus come caps and long arcs, arches, bridge- and wall-like
pencils, and a particularly delicate polar layer. We call this latter
block, starting with caps, the relay.

Here is the input/output vocabulary for building this geometry:

* A persistent frame, and, for a year, a `Print`. Even within a year
  we'll want some variation (notably, different metrics on which to
  design the pencils): combine the print with a `Ledger`. All this
  vocabulary also works for private disk lanes.
* `Loom`: scores used to define footprints and zones.
* `Press`: actual pencils, with optical phase data etc. We'll allow
  variants (`Crop`) to excise part of the relay.

Think in terms of snapshots; even if we have an extra variable such
as a slow angle, the construction inputs are at a **single** angle.
We work both in a zoom and with standard, raw functions; e.g.
`Atlas.Link` for correspondence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

/-- Persistent real data.

In particular `venue` can supply a reference toric metric,
with the circularity needed for the arches. -/
structure Frame where
  world : UIdx
  hall : Hall ℝ
  venue : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ

/-- Fix a year: we know scales (including margins and widths),
lattices, etc., but not yet actual staves. -/
structure Print [Request] [Design] [Forecast] extends Frame where
  year : Almanac ℝ

/-- Data for grazing at the bridge: depth, momentum, offset.
Arguments `t R φ` (equatorial coordinates, `R` scaled radial),
or just `t φ` for the offset. -/
structure Grazing (R : Type) where
  x : R → R → R → R
  ζ : R → R → R → R
  a : R → R → R

/-- Unperturbed data. -/
def Grazing.blank {R : Type} [Field R] : Grazing R :=
  ⟨fun _ r _ => 24 / 100 - r, fun _ _ _ => 0, fun _ _ => 0⟩

/-- Dynamic inputs. `nom` in Cartesian coordinates. -/
structure Ledger (R : Type) where
  nom : (Fin 4 → R) → Matrix (Fin 4) (Fin 4) R
  graze : Grazing R

/-! ## Scores

A footprint describes acquisition up to a given layer. For healing
with ruling primitives we will need careful control of incidence
along pencils, with margins. Here we represent footprints by scores,
which need not be smooth, e.g. a max at a corner. Similarly for
specifying several kinds of zones used in sweeping.
-/

/-- Scores at points in Cartesian coordinates. -/
structure Atlas (R : Type) where
  /-- For layers through a given rank: high inside footprint.
  Relay contribution only; we'll also use combined footprints,
  including short layers. -/
  through : ℤ → (Fin 4 → R) → R
  /-- For upper zone: low inside. -/
  hi : (Fin 4 → R) → R
  /-- Similarly for lower zone. -/
  lo : (Fin 4 → R) → R
  /-- Like lower zone but including space to introduce a
  polar layer. -/
  twin : (Fin 4 → R) → R
  /-- Variant of upper, allowing extra space. -/
  wide : (Fin 4 → R) → R
  /-- Separator test (high above). -/
  sep : (Fin 4 → R) → R

/-- Pencil collection variants; don't affect the scores. -/
inductive Crop
  | full
  | lite
  | lower
deriving DecidableEq, Inhabited

/-! ## Builders -/

/-- Builder for scores. Even in a zoom we work with the original
print (so e.g. the construction can use real rounding). -/
class Loom [Request] [Design] [Forecast] where
  atlasRaw : Print → Ledger ℝ → Atlas ℝ
  atlasK [Zoom] : Hy Print → Ledger K → Atlas K

/-- Builder for the relay staves. Includes bandwidths for angular
tests. -/
class Press [Request] [Design] [Forecast] where
  cells : Crop → Finset Year.Cell
  staveRaw : Print → Ledger ℝ → Crop → Year.Cell → Stave ℝ
  staveK [Zoom] : Hy Print → Ledger K → Crop → Year.Cell → Stave K
  bandRaw : Print → Ledger ℝ → Crop → Year.Cell → (Fin 4 → ℝ) → ℝ
  bandK [Zoom] : Hy Print → Ledger K → Crop → Year.Cell → (Fin 4 → K) → K

/-! ## Representation -/

variable [Zoom]

structure Atlas.Link (a : Atlas K) (r : Hy (Atlas ℝ)) : Prop where
  through (j) : Models (a.through j) (r.through j)
  hi : Models a.hi r.hi
  lo : Models a.lo r.lo
  twin : Models a.twin r.twin
  wide : Models a.wide r.wide
  sep : Models a.sep r.sep

structure Grazing.Link (g : Grazing K) (h : Hy (Grazing ℝ)) : Prop where
  x {t r p : K} {t' r' p' : Hy ℝ} : Reads t t' → Reads r r' → Reads p p' →
    Reads (g.x t r p) (h.x t' r' p')
  ζ {t r p : K} {t' r' p' : Hy ℝ} : Reads t t' → Reads r r' → Reads p p' →
    Reads (g.ζ t r p) (h.ζ t' r' p')
  a {t p : K} {t' p' : Hy ℝ} : Reads t t' → Reads p p' →
    Reads (g.a t p) (h.a t' p')

theorem Grazing.Link.blank : Grazing.Link .blank .blank where
  x _ hr _ := ((Reads.ofNat (A := K) 24).div (.ofNat 100) (by norm_num)).sub hr
  ζ _ _ _ := Reads.zero (A := K)
  a _ _ := Reads.zero (A := K)

structure Ledger.Link (l : Ledger K) (r : Hy (Ledger ℝ)) : Prop where
  nom : Models l.nom r.nom
  graze : l.graze.Link r.graze

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
