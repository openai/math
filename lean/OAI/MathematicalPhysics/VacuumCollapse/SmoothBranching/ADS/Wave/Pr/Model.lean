module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PriceTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeChart

/-!
# Leading model of the fixed-increment problem

Reflecting proof. See ADS, iprice.

* `Loss`: residuals (packet equations, scalar detuning, angular moment
  constraints, two transverse rotation equations).
* `Panel`: a bud with columns and probes. Local shifts around such data.
* `model` (nonlinear) and `L` (the leading linear system).
* `LocalRank`, `MomentSolve`: the two stages of inversion of the latter.

For the leading approximation we work at the reference station. Use
cell equations as in the lattice system; the frequency increments are
now held fixed. We use different controls (columns), without any slowness
restriction across sites.

In particular, we are free to run independent tidal probes at each site.
In the full system this will rely on exporting these probes by curvature
measurements in a disposable region, securing recurrence on a spacetime
with a screen; there are extra rows associated with the calibration of the
measurements. Of these we retain the transverse torque here. We formulate
the torque row directly on the controls; this will permit an exact
definition of the row in the full system without summing estimates of the
torque errors over sites.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

/-! ## Residuals -/

/-- Equations for a fixed increment, in divided variables. -/
@[ext (iff := false)] structure Loss where
  pack : Bank
  scalar : K
  moment : MomentVec
  axis : Axis

namespace Loss

def tuple : Loss ≃ Bank × K × MomentVec × Axis where
  toFun x := (x.pack, x.scalar, x.moment, x.axis)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section

-- Instance search on a product can need larger terms than usual.

set_option synthInstance.maxSize 4096

-- Spell out operations as with `Sh`, for cheap projection reductions.

instance : AddCommGroup Loss :=
  { tuple.addCommGroup with
    zero := ⟨0, 0, 0, 0⟩
    add x y := ⟨x.pack + y.pack, x.scalar + y.scalar, x.moment + y.moment, x.axis + y.axis⟩
    sub x y := ⟨x.pack - y.pack, x.scalar - y.scalar, x.moment - y.moment, x.axis - y.axis⟩
    neg x := ⟨-x.pack, -x.scalar, -x.moment, -x.axis⟩ }

instance : Module K Loss :=
  { tuple.addEquiv.module K with
    smul t x := ⟨t • x.pack, t • x.scalar, t • x.moment, t • x.axis⟩ }

instance : Prices Loss := Gauze.prices tuple
instance : Arcs Loss := Gauze.arcs tuple
instance : Gauze Loss := Gauze.equiv tuple

end

theorem price_iff {p} {x : Loss} : Price p x ↔
    Price p x.pack ∧ Price p x.scalar ∧ Price p x.moment ∧ Price p x.axis :=
  Iff.rfl

theorem arc_iff {x : K → Loss} : Arc x ↔
    Arc (fun s => (x s).pack) ∧
    Arc (fun s => (x s).scalar) ∧
    Arc (fun s => (x s).moment) ∧
    Arc (fun s => (x s).axis) :=
  Iff.rfl

variable (x y : Loss) (a : K)

@[simp] theorem zero_pack : (0 : Loss).pack = 0 := rfl
@[simp] theorem add_pack : (x + y).pack = x.pack + y.pack := rfl
@[simp] theorem sub_pack : (x - y).pack = x.pack - y.pack := rfl
@[simp] theorem neg_pack : (-x).pack = -x.pack := rfl
@[simp] theorem smul_pack : (a • x).pack = a • x.pack := rfl

def eye_pack : Eye Loss Bank :=
  ⟨pack, add_pack, fun _ _ => rfl, fun h => h.1, fun h => h.1⟩

@[simp] theorem zero_scalar : (0 : Loss).scalar = 0 := rfl
@[simp] theorem add_scalar : (x + y).scalar = x.scalar + y.scalar := rfl
@[simp] theorem sub_scalar : (x - y).scalar = x.scalar - y.scalar := rfl
@[simp] theorem neg_scalar : (-x).scalar = -x.scalar := rfl
@[simp] theorem smul_scalar : (a • x).scalar = a • x.scalar := rfl

def eye_scalar : Eye Loss K :=
  ⟨scalar, add_scalar, fun _ _ => rfl, fun h => h.2.1, fun h => h.2.1⟩

@[simp] theorem zero_moment : (0 : Loss).moment = 0 := rfl
@[simp] theorem add_moment : (x + y).moment = x.moment + y.moment := rfl
@[simp] theorem sub_moment : (x - y).moment = x.moment - y.moment := rfl
@[simp] theorem neg_moment : (-x).moment = -x.moment := rfl
@[simp] theorem smul_moment : (a • x).moment = a • x.moment := rfl

def eye_moment : Eye Loss MomentVec :=
  ⟨moment, add_moment, fun _ _ => rfl, fun h => h.2.2.1, fun h => h.2.2.1⟩

@[simp] theorem zero_axis : (0 : Loss).axis = 0 := rfl
@[simp] theorem add_axis : (x + y).axis = x.axis + y.axis := rfl
@[simp] theorem sub_axis : (x - y).axis = x.axis - y.axis := rfl
@[simp] theorem neg_axis : (-x).axis = -x.axis := rfl
@[simp] theorem smul_axis : (a • x).axis = a • x.axis := rfl

def eye_axis : Eye Loss Axis :=
  ⟨axis, add_axis, fun _ _ => rfl, fun h => h.2.2.2, fun h => h.2.2.2⟩

instance : Inhabited Loss := ⟨0⟩

end Loss

/-! ## Local shifts -/

namespace Shift

structure Fits (C : Canopy) (ext : Bool) (r : ℝ) (v : Shift) : Prop where
  X : Sheaf.Fits C ext r v.X
  mobile : C.Mobile r v.lam

/-- Vary packets and occupations; pay the specified level variation. -/
def data (v : Shift) (b : K) : Bud where
  lam := v.lam
  b := b
  w := 0
  W := 0
  nu := 0
  X := v.X

end Shift

structure Panel where
  bud : Bud
  phCol : Clr → Sheaf
  probe : Key → Screen.Signal

namespace Panel
variable (P : Panel)

/-- Mass change due to local shift. -/
def σ (v : Shift) : K := difZ Bud.σ P.bud (v.data 0)

/-- Angular density change. -/
def ρ (v : Shift) : KS2 → K := difZ Bud.ρ P.bud (v.data 0)

variable [Tide]

def chord (k : Key) : Sheaf :=
  testCol (P.probe k) P.bud.X

def bell (k : Key) : Axis :=
  torque (P.probe k) P.bud.lam P.bud.X

/-- Torque contribution. -/
def axis (v : Shift) : Axis := press v.ctrl P.bell

variable [Through]

/-- Linearized cell equation including controls and phase columns. -/
def cell (v : Shift) (b : K) : Sheaf :=
  difZ Bud.G P.bud (v.data b) + (∑ i, v.ph i • P.phCol i) + press v.ctrl P.chord

end Panel

/-! ## System -/

variable [Loft]

structure Ticket.Fits (ext : Bool) (r : ℝ) (v : Ticket) : Prop where
  X : Bank.Fits Loft.tray ext r v.X
  mobile (i) : (Loft.tray i).Mobile r (v.lam i)
  lam : Lifts v.lam
  ph : Lifts v.ph
  ctrl : Lifts v.ctrl

theorem Ticket.fits_iff (ext r) (v : Ticket) :
    Ticket.Fits ext r v ↔
      (∀ i, Shift.Fits (Loft.tray i) (ext && decide (i = 0)) r (v.shift i)) ∧
      Shift.Joint v.shift Set.univ := by
  have e : Sheaf.Joint v.X Set.univ ↔ Bank.Lifts v.X := by
    simp only [Sheaf.Joint, Set.mem_univ, true_and]
  exact ⟨fun h => ⟨fun i => ⟨h.X.site i, h.mobile i⟩, e.mpr h.X.lifts, h.lam, h.ph, h.ctrl⟩,
    fun ⟨hs, hj⟩ => ⟨⟨fun i => (hs i).X, e.mp hj.X⟩, fun i => (hs i).mobile, hj.lam, hj.ph, hj.ctrl⟩⟩

/-- Nonnegative corrections at the specified sites. -/
def Ticket.Cone (room : Room) : Set Ticket :=
  {x | ∀ i, 0 ≤ x.lam i ∧ (Loft.room i ≠ some room → x.lam i = 0)}

structure Loss.Fits (ext : Bool) (r : ℝ) (y : Loss) : Prop where
  pack : Bank.Fits Loft.tray ext r y.pack
  moment : MomentVec.OK r y.moment
  noCot : MomentVec.NoCot y.moment

def origin : Ticket := Ticket.pick Loft.o

variable [Vapor]

/-- Level change due to a change in the array of masses. The local fixed
gas term and response of the lattice are included. -/
def level (ds : Site → K) (i : Site) : K :=
  0 - difZ (fun σ => Vapor.pot σ 0) Loft.o.σ ds i - ds i * Sh.H i

variable [Keys]

def panel (i : Site) : Panel where
  bud := Loft.o.bulb i
  phCol := Loft.phCol i
  probe := Keys.probe i

def Ticket.ds (v : Ticket) (i : Site) : K :=
  difZ Bud.σ (Loft.o.bulb i) ((v.shift i).data 0)

theorem panel_σ (v : Ticket) (i : Site) : (panel i).σ (v.shift i) = v.ds i := rfl

variable [Tide]

@[simp] theorem panel_chord (i : Site) : (panel i).chord = chord i := rfl

@[simp] theorem panel_bell (i : Site) : (panel i).bell = bell i := rfl

def axis (v : Ticket) : Axis :=
  Loom.N⁻¹ • (∫ᶻ i, press (v.ctrl i) (bell i) ∂siteZ)

theorem axis_eq (v : Ticket) :
    axis v = Loom.N⁻¹ • (∫ᶻ i, (panel i).axis (v.shift i) ∂siteZ) := rfl

variable [Through]

/-- Leading nonlinear model; constant terms unimportant. -/
def model (x : Ticket) : Loss where
  pack i := (x.put Loft.o).packet i + press (x.ctrl i) (chord i)
  scalar := Vapor.mass (x.put Loft.o).σ / (Loom.N + 1)
  moment := MomentVec.trig (x.put Loft.o).calm.moment
  axis := axis x

/-- Linearized system at `origin`. -/
def L (v : Ticket) : Loss where
  pack i := (panel i).cell (v.shift i) (level v.ds i)
  scalar := Vapor.mass v.ds / (Loom.N + 1)
  moment := MomentVec.trig (difZ (fun x : Sh => x.calm.moment) Loft.o (v.put 0))
  axis := axis v

/-! ## Inversion stages -/

/-- Rank for cells in isolation. We only ask for the fixed-aperture case
without activation. The solving theorem can be applied at once to the whole
liftable family.

Prescribe the right-hand side in the packet equations. Also prescribe cell
mass changes and level changes independently. -/
class LocalRank : Prop where
  solve {ext r} (hr : r ∈ Set.Icc baseTier (1 + a₁))
      {y : Bank} {ds b : Site → K}
      (hy : Bank.Fits Loft.tray ext r y)
      (hs : Lifts ds) (hb : Lifts b)
      (py : Price (-(c 49 : ℝ)) y) (ps : Price (-(c 49 : ℝ)) ds) (pb : Price (-(c 49 : ℝ)) b) :
    ∃ v, Ticket.Fits ext r v ∧ Price (-(c 54 : ℝ)) v ∧ v.lam = 0 ∧ v.ds = ds ∧
      ∀ i, (panel i).cell (v.shift i) (b i) = y i

/-- Approximately solve for angular moments and the transverse torque
equations while preserving total mass and packet equations. Allows increasing
the aperture and turning on new satellites, in the indicated reservation. -/
class MomentSolve : Prop where
  solve {room : Room} (useRoom : room = .round ∨ room = .pay)
      {r r'} (hl : room.lo ≤ r) (hrs : r < r') (hh : r' ≤ room.hi)
      {m : MomentVec} {a : Axis} (hm : MomentVec.OK r m) (hc : MomentVec.NoCot m)
      (pm : Price 0 m) (pa : Price 0 a) :
    ∃ v, Ticket.Fits false r' v ∧ Price (-(c 69 : ℝ)) v ∧ v ∈ Ticket.Cone room ∧
      Price (c 60) (L v - ⟨0, 0, m, a⟩)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
