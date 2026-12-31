module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.CrownAgency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Award

/-!
# Staged solves: insertion assignments

Here we specify the data used in the insertion arguments and state
all remaining requirements for those arguments:

* `Agency.Licensed` (board configuration, before the
  commitments of `User.Booking`).
* `Agency.Allows` (the veil can be arbitrary if allowed).
* `User.Use` (the play fits the commitments).

The assignments will be eligible in the engine system. We can
already check that they indeed provide the prescribed operators
and seeds: they give exactly the algorithms in `Solver`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Pen Counter ZoomCalc
open Score (Cases)

variable [Request] [Design] [Forecast] {p : Plan} {σ β ρ : Type}

theorem Stamps.waves_eq {menus : p.Leaf → Menu} (s : Stamps p menus σ)
    (n : MI σ) (i : p.Leaf) :
    s.waves n i = leaves (s.pen i) n := by
  rw [waves, leaves, Coin.leaves, Finset.sum_filter]

variable [Zoom]

namespace Agency

variable (a : Agency p σ β ρ)

/-- Omit at least two transaction species in each batch of a given leaf. -/
def Omits (i : p.Leaf) : Prop :=
  ∀ b, ∃ j k, j ≠ k ∧
    (∀ n, MI.basis (a.stamps.pen i (.wave b j n)) ∉ a.D) ∧
    (∀ n, MI.basis (a.stamps.pen i (.wave b k n)) ∉ a.D)

structure Licensed [Finite σ] : Prop extends a.Basic where
  aperture : Aperture a.terrain a.meter a.Ω a.wA a.ether
  frugal {i d d'} : d ∈ a.frugal i → d' ∈ a.frugal i → d + d' ∉ a.D
  missing (i) : a.noPay i → a.Omits i

/-! ### Assignments to leaves -/

abbrev Drapes := Cases β ρ → Veil p (p.menus a.m)

/-- The effective (possibly guard-free) terrain. -/
abbrev land := a.terrain.relax a.relax

variable [Press]

abbrev snap (i : p.Leaf) (b : Cases β ρ) : Snap (i.staff a.m) K :=
  (a.terrain.stage b i).snap (i.menu a.m) i.cell

/-- Rig on effective terrain, for use in validation. -/
def rig (f : a.Drapes) (i : p.Leaf) : Rig p.tune σ β ρ (i.staff a.m) where
  seat := i.seat
  key := i.key a.m
  snap b := (a.land.stage b i).snap (i.menu a.m) i.cell
  stamp := a.stamps.pen i
  drum := (a.terrain.leaflet i).drum (i.menu a.m) i.cell
  veil b := f b i

def setup (book : Score.Gr p.tune σ β ρ) (i : p.Leaf) :
    Setup p.tune σ β ρ (i.staff a.m) where
  gear := a.terrain.gear a.m a.t i
  mill := (a.terrain.leaflet i).mill (i.menu a.m) i.cell
  mast := (a.terrain.soil i).mast
  air := a.air
  book := book
  U := i.band a.t - a.t.fee
  band := i.band a.t
  u := a.u
  frugal := a.frugal i
  noPay := a.noPay i

/-- The colors of the leaf in the effective palette are the
rig's palettes. In particular these are the palettes in the
terminal commitment. -/
theorem palette_pen (f : a.Drapes) (book : Score.Gr p.tune σ β ρ) (i : p.Leaf) (e : Bool) :
    a.palette (i.seat.wing e) = (a.rig f i).palette (a.setup book i) e :=
  a.land.palette_pen ..

theorem rig_room (f : a.Drapes) (i : p.Leaf) : (a.rig f i).room = a.penRoom i := rfl

theorem rig_free (f : a.Drapes) (i : p.Leaf) (b : Cases β ρ) :
    ((a.rig f i).snap b).free = (a.snap i b).free := rfl

theorem rig_device [Chief] (f : a.Drapes) (i : p.Leaf) (b : Cases β ρ) :
    (a.rig f i).device b = (a.snap i b).device (i.key a.m) := by
  unfold Rig.device
  rw [← Snap.device_free, rig_free, Snap.device_free]
  rfl

def Allows (f : a.Drapes) : Prop := ∀ i, (a.rig f i).Veiled a.u

theorem allows_zero : a.Allows 0 :=
  fun _ => .zero rfl _

/-- Pigment conditions, independent of veil. -/
structure Permits (book : Score.Gr p.tune σ β ρ) (i : p.Leaf) (g : Pigment p.tune β ρ) :
    Prop where
  permit : (a.rig 0 i).Permitted (a.setup book i) a.D g
  bound : ∃ r, g.Pays (i.staff a.m) r

variable {a}

theorem Permits.any {book i g} (h : a.Permits book i g) (f : a.Drapes) :
    (a.rig f i).Permitted (a.setup book i) a.D g where
  legible := {
    periodic := h.permit.legible.periodic
    skip := h.permit.legible.skip
    lifts := h.permit.legible.lifts
    hol := h.permit.legible.hol }
  booked := h.permit.booked
  guards := h.permit.guards
  dry := h.permit.dry

end Agency

/-! ### Usage -/

variable [Press]

abbrev Plays (p : Plan) (σ β ρ : Type) := Cases β ρ → Play p σ

namespace Plays
variable (k : Plays p σ β ρ)

abbrev bed (b) := (k b).bed
abbrev lead (b) := k.bed b 0

abbrev pen (i : p.Leaf) : Pigment p.tune β ρ := fun b => (k b).pen i

abbrev tone (h : p.rings) (j : Fin p.tone.notes) (b) := (k b).tone h j

end Plays

namespace User
variable {a : Agency p σ β ρ} (u : User a)

structure Accepts (g : Cases β ρ → MF) : Prop where
  pen (i b) : (a.snap i b).Accepts (i.key a.m) (g b)
  guest (h) : (u.guest h).line.accepts g
  tone (h j) : ((u.tone h).part j).accepts g

structure Use (k : Plays p σ β ρ) : Prop where
  bed : a.Through u.root k.bed
  accepts : u.Accepts k.lead
  pen (i) : a.Permits u.book i (k.pen i)
  tone (h j) : ((u.tone h).part j).takes (k.tone h j)
  bound (h j) {n} : n ∈ a.D → ∃ r, ∀ b, Price r (k.tone h j b n)

end User

/-! ### Room assignments -/

namespace User
variable {a : Agency p σ β ρ} (u : User a)
omit [Press]

def room : p.tune.Packet → Score.Room β ρ :=
  p.packetCases _ a.penRoom (fun h => (u.guest h).room) (fun h => (u.tone h).room)

theorem room_pen (i : p.Leaf) : u.room i.seat.packet = a.penRoom i :=
  p.packetCases_pen ..

theorem room_guest (h : p.visits) : u.room (p.guestSeat h).packet = (u.guest h).room :=
  p.packetCases_guest ..

theorem room_tone (h : p.rings) : u.room (p.toneSeat h).packet = (u.tone h).room :=
  p.packetCases_tone ..

end User

/-! ### Lines and inputs -/

variable [Chief]

namespace User
variable {a : Agency p σ β ρ} (u : User a)

abbrev score (b : Cases β ρ) : Score p.tune :=
  (u.tape b).score (p.years a.m)

variable (f : a.Drapes)

/-- Compiled lines, used with the Hall for the agency.
The pipes are independent of the drapes. -/
def lines : Score.Lines p.tune σ β ρ :=
  p.noteCases _
    (fun i => (a.rig f i).line (a.setup u.book i) a.D)
    (fun h => (u.guest h).line) (fun h => (u.tone h).part)

theorem lines_pen (i : p.Leaf) (j : Fin 3) :
    u.lines f (i.seat.note j) = (a.rig f i).line (a.setup u.book i) a.D j :=
  p.noteCases_pen ..

theorem lines_guest (h : p.visits) :
    u.lines f (p.guestNote h) = (u.guest h).line :=
  p.noteCases_guest ..

theorem lines_tone (h : p.rings) (j : Fin p.tone.notes) :
    u.lines f (p.toneNote h j) = (u.tone h).part j :=
  p.noteCases_tone ..

theorem part_pen (i : p.Leaf) :
    (u.lines f).part i.seat.packet = (a.rig f i).line (a.setup u.book i) a.D :=
  funext (u.lines_pen f i)

theorem part_guest (h : p.visits) :
    (u.lines f).part (p.guestSeat h).packet = (u.guest h).part := by
  funext (j : Fin 1)
  obtain rfl := Subsingleton.elim j (0 : Fin 1)
  exact u.lines_guest f h

theorem part_tone (h : p.rings) :
    (u.lines f).part (p.toneSeat h).packet = (u.tone h).part :=
  funext (u.lines_tone f h)

/-- Identification with pilots computed on the original snapshots. -/
theorem pilot_pen (i : p.Leaf) (j : Fin 3) (b : Cases β ρ) :
    (u.lines f (i.seat.note j)).pilot b =
      ((a.snap i b).device (i.key a.m)).pilot i.seat j := by
  rw [lines_pen, ← a.rig_device f]; rfl

/-- The score made from the lines is the prescribed score. -/
theorem Booking.score {u : User a} (hu : u.Booking) (b : Cases β ρ) :
    a.hall.score (u.lines f) b = u.score b := by
  refine congrArg (Score.mk _) ?_
  funext j θ
  change ((u.lines f j).pilot b θ).toPipe = ((u.tape b).score _).pipe j θ
  cases j using p.noteCases with
  | pen => rw [pilot_pen, Tape.pipe_pen]; rfl
  | guest h => rw [lines_guest, Tape.pipe_guest]; exact (hu.guest h).pipe b θ
  | tone => rw [lines_tone, Tape.pipe_tone]; rfl

variable (k : Plays p σ β ρ)

abbrev ink : Score.Inputs p.tune σ β ρ :=
  fun b => (u.tape b).ink (p.years a.m) a.stamps (f b) (k b)

theorem seed_pen (b : Cases β ρ) (i : p.Leaf) (j : Fin 3) :
    (u.ink f k b).seed (i.seat.note j) = (a.rig f i).seed (k.pen i) j b := by
  rw [ink, Tape.seed_pen, Rig.seed, Agency.rig_device]
  rfl

theorem seed_guest (b : Cases β ρ) (h : p.visits) :
    (u.ink f k b).seed (p.guestNote h) = (u.guest h).thread b :=
  Tape.seed_guest ..

theorem seed_tone (b : Cases β ρ) (h : p.rings) (j : Fin p.tone.notes) :
    (u.ink f k b).seed (p.toneNote h j) = k.tone h j b :=
  Tape.seed_tone ..

variable {u k}

theorem Accepts.lines {g} (h : u.Accepts g) (j : p.tune.Note) :
    (u.lines f j).accepts g := by
  cases j using p.noteCases with
  | pen i => rw [User.lines_pen]; exact h.pen i
  | guest v => rw [User.lines_guest]; exact h.guest v
  | tone v j => rw [User.lines_tone]; exact h.tone v j

theorem Use.takes (h : u.Use k) (hu : u.Booking) (j : p.tune.Note) :
    (u.lines f j).takes (fun b => (u.ink f k b).seed j) := by
  cases j using p.noteCases with
  | pen i j =>
    simp only [lines_pen, seed_pen]
    exact ((h.pen i).any f).takes j
  | guest v =>
    simp only [lines_guest, seed_guest]
    exact (hu.guest v).takes
  | tone v j =>
    simp only [lines_tone, seed_tone]
    exact h.tone v j

end User

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
