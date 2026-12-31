module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Sheaf

/-!
# Fixed-increment problem for the station lattice: variables

Reflecting proof (ADS `iprice`). Once we have a station using a screened fill with zero
drive, we will round its increments to obtain discrete recurrence. Later still there is
a similar problem, to prepay a stress. We need to solve with **fixed** increments,
or perturb the increments in a prescribed way. The station equations are then
augmented, using probes actuated in the disposable region beyond the screen.

Here are the variables `Ticket` (whole system) and `Shift` (local version). They can be
used both as state variables and as tangents. As in `Sh`, we divide through by amplitude
factors depending on the row; at zero occupation the divided equations still apply. See
also `ADS`, chapter I.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

/-- Probe indices. Allow one per species and four more per chamber; unused slots OK. -/
abbrev Key := Clr × Option (Fin 4)

/-- Control amplitudes. -/
abbrev Knobs := Key → K

/-- Variables for the fixed-increment problem. -/
@[ext (iff := false)] structure Ticket where
  /-- Divided packets. -/
  X : Bank
  /-- Occupation numbers. -/
  lam : Site → K
  /-- Phase column multipliers. -/
  ph : Site → Word
  /-- Control amplitudes. -/
  ctrl : Site → Knobs

namespace Ticket

def tuple : Ticket ≃ Bank × (Site → K) × (Site → Word) × (Site → Knobs) where
  toFun x := (x.X, x.lam, x.ph, x.ctrl)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section

-- Instance search on a product can need larger terms than usual.

set_option synthInstance.maxSize 4096

-- Spell out operations as with `Sh`, for cheap projection reductions.

instance : AddCommGroup Ticket :=
  { tuple.addCommGroup with
    zero := ⟨0, 0, 0, 0⟩
    add x y := ⟨x.X + y.X, x.lam + y.lam, x.ph + y.ph, x.ctrl + y.ctrl⟩
    sub x y := ⟨x.X - y.X, x.lam - y.lam, x.ph - y.ph, x.ctrl - y.ctrl⟩
    neg x := ⟨-x.X, -x.lam, -x.ph, -x.ctrl⟩ }

instance : Module K Ticket :=
  { tuple.addEquiv.module K with
    smul t x := ⟨t • x.X, t • x.lam, t • x.ph, t • x.ctrl⟩ }

instance : Prices Ticket := Gauze.prices tuple
instance : Arcs Ticket := Gauze.arcs tuple
instance : Gauze Ticket := Gauze.equiv tuple

end

theorem price_iff {p} {x : Ticket} : Price p x ↔
    Price p x.X ∧ Price p x.lam ∧ Price p x.ph ∧ Price p x.ctrl :=
  Iff.rfl

theorem arc_iff {x : K → Ticket} : Arc x ↔
    Arc (fun s => (x s).X) ∧
    Arc (fun s => (x s).lam) ∧
    Arc (fun s => (x s).ph) ∧
    Arc (fun s => (x s).ctrl) :=
  Iff.rfl

variable (x y : Ticket) (a : K)

@[simp] theorem zero_X : (0 : Ticket).X = 0 := rfl
@[simp] theorem add_X : (x + y).X = x.X + y.X := rfl
@[simp] theorem sub_X : (x - y).X = x.X - y.X := rfl
@[simp] theorem neg_X : (-x).X = -x.X := rfl
@[simp] theorem smul_X : (a • x).X = a • x.X := rfl

def eye_X : Eye Ticket Bank :=
  ⟨X, add_X, fun _ _ => rfl, fun h => h.1, fun h => h.1⟩

@[simp] theorem zero_lam : (0 : Ticket).lam = 0 := rfl
@[simp] theorem add_lam : (x + y).lam = x.lam + y.lam := rfl
@[simp] theorem sub_lam : (x - y).lam = x.lam - y.lam := rfl
@[simp] theorem neg_lam : (-x).lam = -x.lam := rfl
@[simp] theorem smul_lam : (a • x).lam = a • x.lam := rfl

def eye_lam : Eye Ticket (Site → K) :=
  ⟨lam, add_lam, fun _ _ => rfl, fun h => h.2.1, fun h => h.2.1⟩

@[simp] theorem zero_ph : (0 : Ticket).ph = 0 := rfl
@[simp] theorem add_ph : (x + y).ph = x.ph + y.ph := rfl
@[simp] theorem sub_ph : (x - y).ph = x.ph - y.ph := rfl
@[simp] theorem neg_ph : (-x).ph = -x.ph := rfl
@[simp] theorem smul_ph : (a • x).ph = a • x.ph := rfl

def eye_ph : Eye Ticket (Site → Word) :=
  ⟨ph, add_ph, fun _ _ => rfl, fun h => h.2.2.1, fun h => h.2.2.1⟩

@[simp] theorem zero_ctrl : (0 : Ticket).ctrl = 0 := rfl
@[simp] theorem add_ctrl : (x + y).ctrl = x.ctrl + y.ctrl := rfl
@[simp] theorem sub_ctrl : (x - y).ctrl = x.ctrl - y.ctrl := rfl
@[simp] theorem neg_ctrl : (-x).ctrl = -x.ctrl := rfl
@[simp] theorem smul_ctrl : (a • x).ctrl = a • x.ctrl := rfl

def eye_ctrl : Eye Ticket (Site → Knobs) :=
  ⟨ctrl, add_ctrl, fun _ _ => rfl, fun h => h.2.2.2, fun h => h.2.2.2⟩

instance : Inhabited Ticket := ⟨0⟩

end Ticket

/-- Local variables in the same order. -/
@[ext (iff := false)] structure Shift where
  X : Sheaf
  lam : K
  ph : Word
  ctrl : Knobs

namespace Shift

def tuple : Shift ≃ Sheaf × K × Word × Knobs where
  toFun x := (x.X, x.lam, x.ph, x.ctrl)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section

-- Instance search on a product can need larger terms than usual.

set_option synthInstance.maxSize 4096

-- Spell out operations as with `Sh`, for cheap projection reductions.

instance : AddCommGroup Shift :=
  { tuple.addCommGroup with
    zero := ⟨0, 0, 0, 0⟩
    add x y := ⟨x.X + y.X, x.lam + y.lam, x.ph + y.ph, x.ctrl + y.ctrl⟩
    sub x y := ⟨x.X - y.X, x.lam - y.lam, x.ph - y.ph, x.ctrl - y.ctrl⟩
    neg x := ⟨-x.X, -x.lam, -x.ph, -x.ctrl⟩ }

instance : Module K Shift :=
  { tuple.addEquiv.module K with
    smul t x := ⟨t • x.X, t • x.lam, t • x.ph, t • x.ctrl⟩ }

instance : Prices Shift := Gauze.prices tuple
instance : Arcs Shift := Gauze.arcs tuple
instance : Gauze Shift := Gauze.equiv tuple

end

theorem price_iff {p} {x : Shift} : Price p x ↔
    Price p x.X ∧ Price p x.lam ∧ Price p x.ph ∧ Price p x.ctrl :=
  Iff.rfl

theorem arc_iff {x : K → Shift} : Arc x ↔
    Arc (fun s => (x s).X) ∧
    Arc (fun s => (x s).lam) ∧
    Arc (fun s => (x s).ph) ∧
    Arc (fun s => (x s).ctrl) :=
  Iff.rfl

variable (x y : Shift) (a : K)

@[simp] theorem zero_X : (0 : Shift).X = 0 := rfl
@[simp] theorem add_X : (x + y).X = x.X + y.X := rfl
@[simp] theorem sub_X : (x - y).X = x.X - y.X := rfl
@[simp] theorem neg_X : (-x).X = -x.X := rfl
@[simp] theorem smul_X : (a • x).X = a • x.X := rfl

def eye_X : Eye Shift Sheaf :=
  ⟨X, add_X, fun _ _ => rfl, fun h => h.1, fun h => h.1⟩

@[simp] theorem zero_lam : (0 : Shift).lam = 0 := rfl
@[simp] theorem add_lam : (x + y).lam = x.lam + y.lam := rfl
@[simp] theorem sub_lam : (x - y).lam = x.lam - y.lam := rfl
@[simp] theorem neg_lam : (-x).lam = -x.lam := rfl
@[simp] theorem smul_lam : (a • x).lam = a • x.lam := rfl

def eye_lam : Eye Shift K :=
  ⟨lam, add_lam, fun _ _ => rfl, fun h => h.2.1, fun h => h.2.1⟩

@[simp] theorem zero_ph : (0 : Shift).ph = 0 := rfl
@[simp] theorem add_ph : (x + y).ph = x.ph + y.ph := rfl
@[simp] theorem sub_ph : (x - y).ph = x.ph - y.ph := rfl
@[simp] theorem neg_ph : (-x).ph = -x.ph := rfl
@[simp] theorem smul_ph : (a • x).ph = a • x.ph := rfl

def eye_ph : Eye Shift Word :=
  ⟨ph, add_ph, fun _ _ => rfl, fun h => h.2.2.1, fun h => h.2.2.1⟩

@[simp] theorem zero_ctrl : (0 : Shift).ctrl = 0 := rfl
@[simp] theorem add_ctrl : (x + y).ctrl = x.ctrl + y.ctrl := rfl
@[simp] theorem sub_ctrl : (x - y).ctrl = x.ctrl - y.ctrl := rfl
@[simp] theorem neg_ctrl : (-x).ctrl = -x.ctrl := rfl
@[simp] theorem smul_ctrl : (a • x).ctrl = a • x.ctrl := rfl

def eye_ctrl : Eye Shift Knobs :=
  ⟨ctrl, add_ctrl, fun _ _ => rfl, fun h => h.2.2.2, fun h => h.2.2.2⟩

instance : Inhabited Shift := ⟨0⟩

end Shift

/-! ## Presentation by sites -/

namespace Shift

/-- A jointly liftable family. -/
structure Joint {P R : Type} [Reps P R] (f : P → Shift) (U : Set P) : Prop where
  X : Sheaf.Joint (fun p => (f p).X) U
  lam : LiftsOn (fun p => (f p).lam) U
  ph : LiftsOn (fun p => (f p).ph) U
  ctrl : LiftsOn (fun p => (f p).ctrl) U

end Shift

namespace Ticket

def shift (x : Ticket) (i : Site) : Shift :=
  ⟨x.X i, x.lam i, x.ph i, x.ctrl i⟩

def stack (v : Site → Shift) : Ticket :=
  ⟨fun i => (v i).X, fun i => (v i).lam, fun i => (v i).ph, fun i => (v i).ctrl⟩

variable (x y : Ticket) (a : K) (i : Site)

@[simp] theorem stack_shift : stack x.shift = x := rfl
@[simp] theorem shift_stack (v) : (stack v).shift = v := rfl

@[simp] theorem shift_X : (x.shift i).X = x.X i := rfl
@[simp] theorem shift_lam : (x.shift i).lam = x.lam i := rfl
@[simp] theorem shift_ph : (x.shift i).ph = x.ph i := rfl
@[simp] theorem shift_ctrl : (x.shift i).ctrl = x.ctrl i := rfl

@[simp] theorem zero_shift : (0 : Ticket).shift = 0 := rfl
@[simp] theorem add_shift : (x + y).shift = x.shift + y.shift := rfl
@[simp] theorem sub_shift : (x - y).shift = x.shift - y.shift := rfl
@[simp] theorem neg_shift : (-x).shift = -x.shift := rfl
@[simp] theorem smul_shift : (a • x).shift = a • x.shift := rfl

theorem price_shift {p} {x : Ticket} : Price p x ↔ ∀ i, Price p (x.shift i) :=
  ⟨fun h i => ⟨h.1 i, h.2.1 i, h.2.2.1 i, h.2.2.2 i⟩,
   fun h => ⟨fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2.1, fun i => (h i).2.2.2⟩⟩

theorem arc_shift {x : K → Ticket} : Arc x ↔ ∀ i, Arc (fun t => (x t).shift i) :=
  ⟨fun h i => ⟨h.1 i, h.2.1 i, h.2.2.1 i, h.2.2.2 i⟩,
   fun h => ⟨fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2.1, fun i => (h i).2.2.2⟩⟩

def eye_shift : Eye Ticket (Site → Shift) :=
  ⟨shift, add_shift, fun _ _ => rfl, price_shift.mp, arc_shift.mp⟩

/-! ## Embedding in the full lattice variables -/

section Frame

/-- Use the ticket's shared fields; retain the remaining fields of the reference.
The `ctrl` field is not used here. -/
def put (x : Ticket) (z : Sh) : Sh :=
  { z with X := x.X, lam := x.lam, ph := x.ph }

/-- Project a reference state to the shared coordinates. -/
def pick (z : Sh) : Ticket :=
  ⟨z.X, z.lam, z.ph, 0⟩

variable (z w : Sh)

@[simp] theorem put_X : (x.put z).X = x.X := rfl
@[simp] theorem put_lam : (x.put z).lam = x.lam := rfl
@[simp] theorem put_nu : (x.put z).nu = z.nu := rfl
@[simp] theorem put_W : (x.put z).W = z.W := rfl
@[simp] theorem put_f : (x.put z).f = z.f := rfl
@[simp] theorem put_D : (x.put z).D = z.D := rfl
@[simp] theorem put_t : (x.put z).t = z.t := rfl
@[simp] theorem put_k : (x.put z).k = z.k := rfl
@[simp] theorem put_ph : (x.put z).ph = x.ph := rfl

@[simp] theorem pick_X : (pick z).X = z.X := rfl
@[simp] theorem pick_lam : (pick z).lam = z.lam := rfl
@[simp] theorem pick_ph : (pick z).ph = z.ph := rfl
@[simp] theorem pick_ctrl : (pick z).ctrl = 0 := rfl

@[simp] theorem put_pick : (pick z).put z = z := rfl

theorem zero_put_zero : (0 : Ticket).put 0 = 0 := rfl
theorem add_put : (x + y).put (z + w) = x.put z + y.put w := rfl
theorem sub_put : (x - y).put (z - w) = x.put z - y.put w := rfl
theorem smul_put : (a • x).put (a • z) = a • x.put z := rfl

theorem price_put {x : Ticket} {z : Sh} {p} (hx : Price p x) (hz : Price p z) :
    Price p (x.put z) := by
  obtain ⟨_, _, hn, hw, hf, hD, ht, hk, _⟩ := Sh.price_iff.mp hz
  exact ⟨hx.1, hx.2.1, hn, hw, hf, hD, ht, hk, hx.2.2.1⟩

theorem arc_put {x : K → Ticket} {z : K → Sh} (hx : Arc x) (hz : Arc z) :
    Arc (fun t => (x t).put (z t)) := by
  obtain ⟨_, _, hn, hw, hf, hD, ht, hk, _⟩ := Sh.arc_iff.mp hz
  exact ⟨hx.1, hx.2.1, hn, hw, hf, hD, ht, hk, hx.2.2.1⟩

def eye_put : Eye (Ticket × Sh) Sh :=
  ⟨fun x => x.1.put x.2, fun _ _ => rfl, fun _ _ => rfl,
    fun h => price_put h.1 h.2, fun h => arc_put h.1 h.2⟩

def eye_pick : Eye Sh Ticket where
  view := pick
  add _ _ := Ticket.ext rfl rfl rfl (add_zero _).symm
  smul a _ := Ticket.ext rfl rfl rfl (smul_zero a).symm
  price h := ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2, .zero⟩
  arc h := ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2, .const _⟩

theorem put_sub_ref : x.put z - z = (x - pick z).put 0 := by
  simpa only [put_pick, sub_self] using (x.sub_put (pick z) z z).symm

theorem add_put_const : (x + y).put z = x.put z + y.put 0 := by
  simpa only [add_zero] using x.add_put y z 0

end Frame
end Ticket

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
