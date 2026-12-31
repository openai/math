module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WaveBud
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoCanopy

/-!
# Single-cell finite rows

Reflecting proof, cell mechanics (ADS hcell).

* `Stem`: a bud supplied with ruling geometry.
* Pin a chamber's center, size, orientation by imposing moment conditions on just one
  profile. For instance size pinning is by consistency between reference impact and
  the ratio of angular momentum to energy.
* `ktMap`: augmented tangent map. Includes gradient columns dual to chamber motions.
  Solving such a system is a preparatory step; for instance it makes the remaining
  finite-dimensional equations clear. See also `lockMap` where the simple level input
  is replaced by a dilation multiplier.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

@[ext (iff := false)] structure Stem extends Bud where
  can : Canopy

instance : Inhabited Stem := ⟨⟨default, default⟩⟩

namespace Stem

def car (i : Clr) : Word := Pi.single i 1

def wave (s : Stem) (i : Clr) : Rad := s.X (car i)

variable (s : Stem)

/-- A liftable family. -/
structure Joint {P R : Type} [Reps P R] (f : P → Stem) (U : Set P) : Prop where
  bud : Bud.Joint (fun p => (f p).toBud) U
  frm : LiftsOn (fun p => (f p).can.frm) U
  flag : LiftsOn (fun p => (f p).can.flag) U
  τ : LiftsOn (fun p => (f p).can.τ) U
  b : LiftsOn (fun p => (f p).can.b) U
  f_lifts : LiftsOn (fun p : P × K => fun i => (f p.1).can.f i p.2) {p | p.1 ∈ U}

/-- Replace just bud. -/
def put (x : Bud) : Stem := ⟨x, s.can⟩

def mark :=
  (s.toBud, s.can.frm, s.can.flag, s.can.τ, s.can.b, s.can.f)

instance : Prices Stem := Gauze.prices mark
instance : Arcs Stem := Gauze.arcs mark

/-- Species energies (including divided satellite energy); assign remainder
from harmonics all to color 1. -/
def ears : Word :=
  fun i => if i = 1 then
    s.σ - ∑ j ∈ Finset.univ.erase (1 : Clr),
      (if j = 0 then s.lam else 1) * waveMass (s.wave j)
    else waveMass (s.wave i)

/-! ### Pins -/

def Active (i : Clr) : Prop := s.can.flag i ≠ 0

/-- Is the chamber representative. -/
def Pin (i : Clr) : Prop :=
  s.Active i ∧ |s.can.flag i| = (i.val : K)

/-- Frame axis (indexed 0, 1, 2 for x, y, z). -/
def body (k : Fin 3) : Fin 3 → K :=
  fun j => KS3.rotate s.can.frm j k

open Pack

/-- Four centered first moments as operators, in order:
time of closest approach, scale, first tilt, second tilt.
Tilts are about the first and second body axes. -/
def pinOp (i : Clr) (v : Rad) : Fin 4 → Rad :=
  let a := (s.can.impact i)⁻¹
  let e := mADens 1 v
  arr4
    (mATime 1 v - s.can.τ i • e)
    (a • rang (s.body 2) v - e)
    (-(a • rang (s.body 1) v))
    (a • rang (s.body 0) v)

open Classical

def pins (i : Clr) (k : Fin 4) : K :=
  if s.Pin i then
    let v := s.wave i
    (kip2 v (s.pinOp i v k)).re / waveMass v
  else 0

/-- Normalized gradient columns on the chamber representative only. -/
def geoCol (i : Clr) (k : Fin 4) : Sheaf :=
  if s.Pin i then
    let v := s.wave i
    Pi.single (car i) ((waveMass v)⁻¹ • s.pinOp i v k)
  else 0

/-- Phase column, dual to infinitesimal phase rotation in twice-real pairing of
carrier profiles. -/
def phCol (i : Clr) : Sheaf :=
  if s.Active i then
    let v := s.wave i
    Pi.single (car i) ((2 * (kip2 v v).re)⁻¹ • KC.I • v)
  else 0

def phaseTest (x : Sheaf) : Word :=
  fun i => 2 * (kip2 (s.phCol i (car i)) (x (car i))).re

end Stem

/-! ## Tangent equations -/

abbrev GeoVec := Clr → Fin 4 → K

/-- Augmented variables. -/
@[ext (iff := false)] structure Aux where
  y : Bud
  geo : GeoVec
  phase : Word

namespace Aux

def tuple : Aux ≃ Bud × GeoVec × Word where
  toFun x := (x.y, x.geo, x.phase)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section

-- Instance search on a product can need terms larger than the usual limit.

set_option synthInstance.maxSize 4096

-- Spell out operations for cheaper reduction at projections.

instance : AddCommGroup Aux :=
  { tuple.addCommGroup with
    zero := ⟨0, 0, 0⟩
    add x y := ⟨x.y + y.y, x.geo + y.geo, x.phase + y.phase⟩
    sub x y := ⟨x.y - y.y, x.geo - y.geo, x.phase - y.phase⟩
    neg x := ⟨-x.y, -x.geo, -x.phase⟩ }

instance : Module K Aux :=
  { tuple.addEquiv.module K with
    smul t x := ⟨t • x.y, t • x.geo, t • x.phase⟩ }

instance : Prices Aux := Gauze.prices tuple
instance : Arcs Aux := Gauze.arcs tuple
instance : Gauze Aux := Gauze.equiv tuple

end

theorem price_iff {p} {x : Aux} : Price p x ↔
    Price p x.y ∧ Price p x.geo ∧ Price p x.phase :=
  Iff.rfl

theorem arc_iff {x : K → Aux} : Arc x ↔
    Arc (fun s => (x s).y) ∧ Arc (fun s => (x s).geo) ∧ Arc (fun s => (x s).phase) :=
  Iff.rfl

variable (x y : Aux) (a : K)

@[simp] theorem zero_y : (0 : Aux).y = 0 := rfl
@[simp] theorem add_y : (x + y).y = x.y + y.y := rfl
@[simp] theorem sub_y : (x - y).y = x.y - y.y := rfl
@[simp] theorem neg_y : (-x).y = -x.y := rfl
@[simp] theorem smul_y : (a • x).y = a • x.y := rfl

def eye_y : Eye Aux Bud :=
  ⟨Aux.y, add_y, fun _ _ => rfl, fun h => h.1, fun h => h.1⟩

@[simp] theorem zero_geo : (0 : Aux).geo = 0 := rfl
@[simp] theorem add_geo : (x + y).geo = x.geo + y.geo := rfl
@[simp] theorem sub_geo : (x - y).geo = x.geo - y.geo := rfl
@[simp] theorem neg_geo : (-x).geo = -x.geo := rfl
@[simp] theorem smul_geo : (a • x).geo = a • x.geo := rfl

def eye_geo : Eye Aux GeoVec :=
  ⟨geo, add_geo, fun _ _ => rfl, fun h => h.2.1, fun h => h.2.1⟩

@[simp] theorem zero_phase : (0 : Aux).phase = 0 := rfl
@[simp] theorem add_phase : (x + y).phase = x.phase + y.phase := rfl
@[simp] theorem sub_phase : (x - y).phase = x.phase - y.phase := rfl
@[simp] theorem neg_phase : (-x).phase = -x.phase := rfl
@[simp] theorem smul_phase : (a • x).phase = a • x.phase := rfl

def eye_phase : Eye Aux Word :=
  ⟨phase, add_phase, fun _ _ => rfl, fun h => h.2.2, fun h => h.2.2⟩

instance : Inhabited Aux := ⟨0⟩

structure Joint {X R : Type} [Reps X R] (x : X → Aux) (U : Set X) : Prop where
  y : Bud.Joint (fun p => (x p).y) U
  geo : LiftsOn (fun p => (x p).geo) U
  phase : LiftsOn (fun p => (x p).phase) U

end Aux

namespace Stem
open Classical

variable (s : Stem)

def dEars (y : Bud) : Word :=
  difZ (fun x => (s.put x).ears) s.toBud y

def dPins (y : Bud) : GeoVec :=
  difZ (fun x => (s.put x).pins) s.toBud y

def cols (a : Aux) : Sheaf :=
  ∑ i, ((∑ k, a.geo i k • s.geoCol i k) + a.phase i • s.phCol i)

variable [Through]

def dG (y : Bud) : Sheaf := difZ Bud.G s.toBud y

/-- KT system. Output entries:
* `y.X`: linearization plus columns
* `y.nu`: species-energy differentials
* `geo`: pin differentials
* `phase`: linear phase tests
* `y.lam`, `y.b`, `y.w`, `y.W`, and unused slots: identity. -/
def ktMap (a : Aux) : Aux where
  y := { a.y with
    X := s.dG a.y + s.cols a
    nu := fun i => if s.Active i then s.dEars a.y i else a.y.nu i }
  geo i := if s.Pin i then s.dPins a.y i else a.geo i
  phase i := if s.Active i then s.phaseTest a.y.X i else a.phase i

/-- Locked version: for ordinary cells. Prescribe dilation column multiplier instead
of level. -/
def lockMap (a : Aux) : Aux :=
  { s.ktMap a with y.b := a.geo 1 1 }

end Stem

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
