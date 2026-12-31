module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeAngleMesh
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticePlay

/-!
# Repeated motif of station programs

Reflecting proof, synthesis (`ADS`, especially layout and reserves).
Organize ordinary sites into motifs. Repeat the *same* program on
each motif; within a motif, make it palindromic (port and route).

Program data (`Script`) break the motifs further into sectors (one
excursion each). At the start of each motif, certain sectors are reserved
as slots for implementing corrections (`slotLeft`). Variable sector
lengths in other parts are used to establish isotropy for the motif
at baseline.

Only the geometric data are repeated: each site still has a rotation,
and scalar equilibria will see the whole array.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block]

namespace Motif

def roomCode : Option Room → K
  | none => -1
  | some .first => 0
  | some .second => 1
  | some .round => 2
  | some .pay => 3

/-- Port of the primary buffer (first slot). -/
def homePort : Mem.Port := Angle.port false 0 0

/-- Project radiation by averaging over the discrete spins. -/
def fold (f : KS2 → K) (x : KS2) : K :=
  ∫ᶻ a, f (KS2.rotate (KS3.az (Angle.spin a))⁻¹ x) ∂Angle.spinZ

/-- Spin index associated to an integer number of rotation steps. -/
def azIndex (n : K) : K :=
  turnSeed * n - K.floor (turnSeed * n / turnPeriod) * turnPeriod

variable [Loom]

/-- Grid of motif indices starting at zero, counting measure. -/
abbrev copyZ : MeasureZ K :=
  gridBoxZ 0 (Loom.R - 1)

/-- Sites per half-motif. -/
def half : K := Loom.N / (2 * Loom.R)

/-- Grid of indices *within* each motif, starting at zero, counting measure. -/
abbrev intraZ : MeasureZ K :=
  gridBoxZ 0 (2 * half - 1)

def cell (r j : K) : Site :=
  Site.pick (2 * half * r + 1 + j)

def copy (i : Site) : K :=
  K.floor (((i : K) - 1) / (2 * half))

def midpoint (r : K) : K :=
  K.pi * (r + 1/2) / Loom.R

/-- Length of a run inside a fixed slot. A multiple of the rotation period. -/
def leg : K :=
  turnPeriod * K.floor (mon (c 62) * half / turnPeriod)

/-- Starting intra-motif index of a ten-leg fixed slot. -/
def slotLeft (m k : K) (room : Room) : K :=
  10 * leg * (4 * (Angle.pitchCount * m + k) + roomCode (some room))

/-- Intra-slot coordinate, counting measure. -/
abbrev runZ : MeasureZ K := gridBoxZ 0 (10 * leg - 1)

def slotSite (room : Room) (r m k h : K) : Site :=
  cell r (slotLeft m k room + h)

end Motif

variable [Loom]

/-- Sector program on ordinary sites. `lo`, `hi` inclusive.
Each sector is one excursion; scale is a number of sites for a
vertical buffer or a one-way transition along the route. -/
class Script where
  lo : Site → K
  hi : Site → K
  scale : Site → K
  port : Site → Mem.Port
  /-- Marker for reserving slots. Need not respect palindrome. -/
  room : Site → Option Room
  /-- On a marked slot: channel and pitch indices. -/
  chan : Site → K
  node : Site → K

namespace Script

variable [Script]

def run (i : Site) : K := i - lo i

def inset (i : Site) : K :=
  min (run i) (hi i - i)

def t (i : Site) : K :=
  K.smoothTransition (inset i / scale i - 1)

end Script

open Script Motif

/-- Geometry and slots of the program. -/
class ScriptOK [Script] : Prop where
  port_admits (i : Site) : (port i).Admits
  port_edge (i : Site) : mon 257 ≤ 1 - (port i).c

  lifts_lo : Lifts lo
  lifts_hi : Lifts hi
  lifts_scale : Lifts scale
  lifts_port : Lifts port
  lifts_t : Lifts t
  lifts_room : Lifts (fun i => roomCode (room i))
  lifts_chan : Lifts chan
  lifts_node : Lifts node

  lo_int (i : Site) : IntK (lo i)
  hi_int (i : Site) : IntK (hi i)
  sector (i : Site) : i ≠ 0 →
    0 < lo i ∧ lo i ≤ i ∧ (i : K) ≤ hi i ∧ hi i ≤ Loom.N
  sector_fixed (i j : Site) : i ≠ 0 → lo i ≤ j → (j : K) ≤ hi i →
    lo j = lo i ∧ hi j = hi i ∧ scale j = scale i ∧ port j = port i ∧
    room j = room i ∧ chan j = chan i ∧ node j = node i ∧ copy j = copy i
  scale_large (i : Site) : i ≠ 0 → mon (-0.95 * Jj) ≤ scale i
  sector_length (i : Site) : i ≠ 0 → 10 * scale i ≤ hi i + 1 - lo i
  room_zero : room 0 = none
  home (i : Site) :
    (i : K) ≤ mon (-0.8 * Jj) ∨ Loom.N - i ≤ mon (-0.8 * Jj) →
    port i = homePort ∧ t i = 0
  repeats (r j : K) : r ∈ copyZ.set → j ∈ intraZ.set →
    port (cell r j) = port (cell 0 j) ∧ t (cell r j) = t (cell 0 j)
  palindrome (i j : Site) : (i : K) + j = Loom.N + 1 → port i = port j ∧ t i = t j

  slot (c : Room) (r m k h : K) :
    r ∈ copyZ.set → m ∈ (Angle.chanZ a₁).set → k ∈ Angle.pitchZ.set → h ∈ runZ.set →
    let i := slotSite c r m k h
    run i = h ∧ hi i = lo i + 10 * leg - 1 ∧ scale i = leg ∧
    port i = Angle.port (Angle.satellite m) m k ∧ room i = some c ∧
    chan i = m ∧ node i = k ∧ copy i = r
  of_room (i : Site) (c : Room) : room i = some c →
    copy i ∈ copyZ.set ∧ chan i ∈ (Angle.chanZ a₁).set ∧ node i ∈ Angle.pitchZ.set ∧
    run i ∈ runZ.set ∧ slotSite c (copy i) (chan i) (node i) (run i) = i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
