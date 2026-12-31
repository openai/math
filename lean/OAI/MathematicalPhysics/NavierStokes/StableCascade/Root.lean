module

public import OAI.Analysis.AsymptoticField.Expo.ExponentPriorities
public import OAI.Analysis.AsymptoticField.Sequence
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Labels
public import OAI.Analysis.VectorCalculus.Definition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Book.MatrixPacketOperations


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open Analysis.AsymptoticField
open ResponseSwitch (Phase)

namespace MemoryGeometry

/-- A power table at one ordinary scale. -/
structure Root where
  /-- Exponent parameters. -/
  p : Params
  /-- Scale to use for raw powers. -/
  calendar : Scale
  /-- Index for evaluation. -/
  tick : ℕ

namespace Root

abbrev system [s : Scale] [p : Params] (i : ℕ) : Root :=
  ⟨p, s, i⟩

variable (x : Root)

/-- Ambient powers. -/
abbrev power (a : ℝ) : ℝ := @scalePower x.calendar a x.tick

/-- T-small-exponent powers. -/
abbrev e (q : ℚ) := x.power (x.p.S q)

/-- T-large-exponent powers. -/
abbrev big (q : ℚ) := x.power (x.p.B q)

/-- V-large-exponent powers. -/
abbrev high (q : ℚ) := x.power (@Expo.visc x.p * x.p.B q)

/-! ## Scales

### Global and through-trip -/

/-- Inverse square root viscosity scale. -/
abbrev V := x.power (@Expo.visc x.p)

/-- Slot ratio. -/
abbrev n := x.power 1e100

/-- Aperture stretch ratio. -/
abbrev Q := x.power (@Expo.visc x.p * x.p.S 981)

/-- Side length unit. -/
abbrev ρ := x.power (1e100 * (x.p.S 220 - x.p.S 1040))

/-- Tiny width (representing `HarmonicTransfer.TwoRegionControl.width 1`; keep the factor of one). -/
abbrev w := x.power (1e100 * (-(1e-6 * x.p.S 1040 * 1)))

abbrev H := x.e 185

/-! ### Shared within each chamber

See also the cap records at kit calls.
-/

/-- Minus packet-buffer parameter (not the slot ratio). -/
abbrev N := x.e 146

/-- Main packet-buffer parameter. -/
abbrev N' := x.e 214

abbrev L := x.e 218

abbrev M := x.e 265

abbrev E0 := x.power (@Expo.memOrd x.p / 2)

/-- Emission visibility. -/
abbrev τ := (x.high 936)⁻¹

/-! ### Memory parameters

`m` (minus), `i` (minus ingress), `o` (ordinary),
`t` (spectator).
-/

abbrev Em := x.power (@Expo.memOrd x.p - 2 * 1e100)

abbrev Ei := x.power (@Expo.memOrd x.p - 1e100)

abbrev Eo := x.power (@Expo.memOrd x.p)

abbrev Et := x.power (@Expo.memSpec x.p)

abbrev E : Station → ℝ
  | .ord => x.Eo
  | .spec => x.Et

/-- Cell length. -/
abbrev h (E : ℝ) := x.V ^ (-2 / 3 : ℝ) * E

/-- Script pitch. -/
abbrev g (E : ℝ) := x.h E * E ^ (30 : ℝ)

/-- Coarser pitch, also for backup. -/
abbrev coarse (E : ℝ) := x.h E * E ^ (33 : ℝ)

/-- Raw-output pitch. -/
abbrev mesh (b : Station) := x.h (x.E b) * x.E b ^ (40 : ℝ)

/-- Raw-output cube scale. -/
abbrev B := x.e 246

/-- Separation: ordinary and spectator stations. -/
abbrev c := x.e 242

/-- Session array scale. -/
abbrev cGR := x.e 250

/-- Large book page cap in a station. -/
abbrev D (b : Station) := (x.h (x.E b)) ^ (-3 : ℝ) * x.E b ^ (-117 : ℝ)

/-! ### Sizes -/

/-- Lane count budget for scripts. -/
def lanes := ⌊x.e 285⌋₊

abbrev allowance := x.e 289

/-- Sizes for internal books, including precise spacings of the output and session arrays. -/
structure Pins (d : Dim) : Prop where
  j : (d.j : ℝ) = 64 * (2 * x.w * x.Q * x.H ^ 105) ^ 2 * x.H ^ 104
  u : (d.u : ℝ) = x.e 204
  z : (d.z : ℝ) = x.big 906
  K : (d.K : ℝ) = x.e 400
  R : (d.R : ℝ) = x.V ^ (0.01 : ℝ)
  raw (b : Station) : x.mesh b * (2 : ℝ) ^ d.bitsRaw b = 8 * x.B
  gr : x.g x.Eo * (2 : ℝ) ^ d.bitsGR = x.Eo ^ (-10 : ℝ)
  masks : (d.masks : ℝ) = x.e 290

end Root

/-- Even a crude count of addresses suffices for some volume bounds. -/
class Count [Scale] [Params] [Width] : Prop where
  cell : Ev i, ∀ c, Fintype.card ((Width.table i).cell c) ≤ (Root.system i).V ^ 3
  port : Ev i, ∀ p, Fintype.card ((Width.table i).Port p) ≤ (Root.system i).V ^ 3

end MemoryGeometry

namespace Width

open MemoryGeometry

/-- Shapes with exact binary-factor sizes; scale identities hold eventually. -/
class Sized [Scale] [Params] [Width] : Prop where
  constant : ∃ d : ℕ, ∀ i, (table i).d = d
  y (i : ℕ) : (table i).y = 4 * (table i).j
  j_dyadic (i : ℕ) : ∃ w : ℕ, (table i).j = 2 ^ w
  u_dyadic (i : ℕ) : ∃ w : ℕ, (table i).u = 2 ^ w
  z_dyadic (i : ℕ) : ∃ w : ℕ, (table i).z = 2 ^ w
  r_dyadic (i : ℕ) : ∃ w : ℕ, (table i).R = 2 ^ w
  pins : Ev i, (Root.system i).Pins (table i)

/-- Smaller handle for polynomial growth. -/
class Poly [Scale] [Width] : Prop where
  u : PolyGrowth (fun i => ((table i).u : ℝ))
  y : PolyGrowth (fun i => ((table i).y : ℝ))

/-- Finer handle when critical: growth costs only a tiny power of `V`. -/
class Narrow [Scale] [Params] [Width] : Prop where
  u : (fun i => ((table i).u : ℝ)) ≼ scalePower (Expo.visc * 0.00001)
  y : (fun i => ((table i).y : ℝ)) ≼ scalePower (Expo.visc * 0.00001)

end Width

/-!
## Reference sites

Addresses for the storage and passage of markers, the other cargo
and the session (GR) and writing cubes. Endpoint positions in unposed slot
coordinates, coordinate order X,Z,Y.
-/

namespace MemoryGeometry

open LocalizedVorticity Book Matrix

namespace Root

variable (x : Root)

/-! ### Journeys -/

abbrev spanW (a : ℝ) := x.ρ * x.w ^ a

/-- Workspace scale during minus. -/
abbrev W := x.spanW 0.91

/-- Donation length. -/
abbrev gift := 8 * x.spanW 0.82

/-- Center for minus assembly, trip departure and receiving donations. -/
def recipient : R3 := (x.spanW 0.80) • unitVec 0

/-- Return area for the side route; starting point for handing off arrivals. -/
def donor : R3 := x.recipient - x.gift • unitVec 0

def subreserve : R3 := x.recipient + x.spanW 0.82 • unitVec 1

/-- Diagonal shift into a particular lane. -/
def offsetM (k : ℕ) : R3 :=
  WithLp.toLp 2 fun _ => x.h x.Em * (128 * x.N) * k

/-- Direct-route translation at departure. -/
def cabinShift : R3 :=
  x.recipient - x.W • unitVec 2 + x.offsetM 4

/-- Per-house reference for the linear contribution to departure position. -/
def axis (i : Fin 3) : R3 :=
  let d := x.H ^ (-0.05 : ℝ)
  ![d • unitVec 2, (-d) • unitVec 2, x.w ^ (0.97 : ℝ) • unitVec 1] i

def hub (i : Fin 3) : R3 :=
  x.axis i + (((i : ℕ) : ℝ) * x.w ^ (0.96 : ℝ)) • unitVec 0

/-- Diagonal entries in the departure label chart. -/
def diag : Fin 3 → ℝ :=
  ![x.ρ * (x.n ^ 3) ^ 2 * x.Q⁻¹, x.ρ * (x.n ^ 3)⁻¹, x.ρ * (x.n ^ 3)⁻¹]

/-- Local contribution to departure position on the side route. -/
def content (i : Fin 3) (s : R3) : R3 :=
  WithLp.toLp 2 fun j => x.diag j * (s j - x.axis i j)

/-- Departure from the minus chamber; none is ToMain. -/
def start (i : Option (Fin 3)) (s : R3) : R3 :=
  match i with
  | none => x.cabinShift + s
  | some i => x.recipient + x.ρ • x.hub i + x.content i s

/-- Arrival (at main or next minus). -/
def finish (i : Option (Fin 3)) (s : R3) : R3 :=
  match i with
  | none => s
  | some i => x.donor + x.ρ • x.hub i + x.n • x.content i s

structure Side (i : Fin 3) (s : R3) : Prop where
  x_le : |s 0| ≤ 2 * x.w
  z_le : |s 1 - x.axis i 1| ≤ 2 * x.w
  depth_le : |s 2| ≤ x.H ^ (-0.9 : ℝ)
  pos : i = 0 → x.H ^ (-86 : ℝ) ≤ s 2
  neg : i = 1 → x.H ^ (-86 : ℝ) ≤ -s 2
  backup : i = 2 → |s 2| ≤ x.H ^ (-200 : ℝ)

/-- Validity about a booked site. Only on the center; leaves buffers. -/
def Site (i : Option (Fin 3)) (s : R3) : Prop :=
  match i with
  | none => ‖s‖ ≤ 1
  | some i => x.Side i s

/-! ### Main-chamber sites -/

def center : Station → R3
  | .ord => 0
  | .spec => x.c • unitVec 0

/-- Writing cell cube. -/
def raw {d : Dim} {b : Station} (j : d.Raw b) : R3 :=
  WithLp.toLp 2 fun i =>
    x.center b i - 4 * x.B + x.mesh b * (j i : ℕ)

/-- Session detector array. -/
def gr {d : Dim} (j : d.GR) : R3 :=
  x.cGR • unitVec 0 + (WithLp.toLp 2 fun i => x.g x.Eo * (j i : ℕ))

end Root

/-! ### Marker positions -/

/-- Integer coordinates relative to a local origin. -/
structure Map (A : Type) where
  addr : Addr A
  site : A → Book.Site

def Map.Placed {A} (M : Map A) : Prop :=
  @Book.Rect A M.addr (fun i => ⟨0, M.site i⟩)

/-- Marker labels; two address books (receivers and sign emitters, latter
in three lanes) with sites for precise placement. -/
structure Micro (d : Dim) where
  y : Map d.Y
  j : Map d.J
  mic : d.Y → R3
  sign : Fin 3 → d.J → R3

namespace Micro

structure Ready (x : Root) {d : Dim} (m : Micro d) : Prop where
  y : m.y.Placed
  j : m.j.Placed
  mic i : x.Side 0 (m.mic i)
  sign t i : x.Side 1 (m.sign t i)
  mic_place i k :
    x.content 0 (m.mic i) k = x.coarse x.Em * m.y.site i k
  sign_place t i k :
    x.content 1 (m.sign t i) k =
      x.coarse x.Em * m.j.site i k + x.offsetM (t.val + 1) k

end Micro

/-- Marker books supplied before booking. -/
class Plank [Width] where
  micro (i : ℕ) : Micro (Width.table i)

class Plank.Law [Scale] [Params] [Width] [Plank] : Prop where
  ready : Ev i, Micro.Ready (Root.system i) (Plank.micro i)

end MemoryGeometry

/-!
## Travel roster

Markers and other cargo are grouped into heterogeneous books by
the crews and carry on two routes. The direct route (minus to main)
is labelled here `.early`; the aperture route (side) is `.late`.
Ports include special slots (seed, respectively emitters); the other
slots are cargo ports. Phase is also the receiving chamber.
-/

namespace Crew

/-- Allocation of the three houses for the side trip.
Backup = house 2. -/
def side : Crew → Fin 3
  | .mic => 0
  | .sign => 1
  | _ => 2

end Crew

namespace MemoryGeometry

namespace Dim

variable (d : Dim)

def portCrew {p : Phase} : d.Port p → Crew
  | .inl _ => Crew.busy p
  | .inr j => j.1

/-- Which house, if carrying through the aperture (`late`). -/
def box : {p : Phase} → d.Port p → Option (Fin 3)
  | .late => fun j => some (d.portCrew j).side
  | .early => fun _ => none

abbrev receiver (i : d.Y) : d.Cargo .late := ⟨Crew.Player.mic.worker, i⟩

abbrev mic (i : d.Y) : d.Port .late := .inr (d.receiver i)

abbrev sign (t : Fin 3) (i : d.J) : d.Port .late := .inl (t, i)

end Dim

/-- Booking coordinates (site labels) and scan codes. -/
structure Manifest (d : Dim) where
  label : (p : Phase) → d.Port p → R3
  /-- Which translation (one of three) will be used, on departures of the
  non-spending cargo for the side trip. -/
  scan : d.Cargo .late → Fin 3

namespace Manifest

variable {d : Dim} (m : Manifest d) (x : Root)

abbrev start (p : Phase) (j : d.Port p) :=
  x.start (d.box j) (m.label p j)

abbrev finish (p : Phase) (j : d.Port p) :=
  x.finish (d.box j) (m.label p j)

structure Booked : Prop where
  site (p) (j : d.Port p) : x.Site (d.box j) (m.label p j)

/-- Uses the supplied marker labels; sets receiver scan
codes by first site coordinate mod three. -/
structure Drawn (plank : Micro d) : Prop where
  mic i : m.label .late (d.mic i) = plank.mic i
  scan i : m.scan (d.receiver i) = Fin.ofNat 3 ((plank.y.site i 0 % 3).toNat)
  sign t i : m.label .late (d.sign t i) = plank.sign t i

end Manifest

class Roster [Width] where
  manifest (i : ℕ) : Manifest (Width.table i)

namespace Roster

class Sound [Scale] [Params] [Width] [Roster] : Prop where
  booked : Ev i, (manifest i).Booked (Root.system i)

class Marked [Scale] [Width] [Roster] [Plank] : Prop where
  drawn : Ev i, (manifest i).Drawn (Plank.micro i)

end Roster
end MemoryGeometry
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
