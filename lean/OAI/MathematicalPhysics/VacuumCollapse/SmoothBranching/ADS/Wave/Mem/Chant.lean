module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.LowTame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.ProbeSymbols

/-!
# Sounding a membrane with a probe

Reflecting proof: inputs to response calculations (ADS hcell, iprice).
Four probes per chamber will have leading behavior odd under inversion
of the screen coordinates. They test the four rigid displacements. For
resolving species, we'll instead use probes with even leading symbol;
their different time profiles are set by inverse widths.

* `Piper`: even and odd calls, for signals testing a cell.
* `Tune`: forcing choices including these and a few auxiliary ones.
* `Seat.strike`: leading forcing in the cell chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open Ultra Pr Pack Screen

section
variable [Zoom]

namespace Piper

def tap (t : K) : Call :=
  { tap := fun x => (1 + (t*x)^2)⁻¹ }

def odd (k : Fin 4) : Call :=
  arr4 { tap := id }
       { slope := -1 }
       { mix := arr2 0 1 }
       { mix := arr2 (-1) 0 }
    k

/-- Odd symbol in normalized coordinates. -/
def bowed (k : Fin 4) (a : Bowl) (ψ : K) (u : Y → KC) (x : Y) : KC :=
  let q := a.D ψ
  let z := x 1 / q
  let p := (a.sign / q) • (-KC.I * difZ u x (arr2 0 1))
  arr4
    ((x 0 / q) • u x)
    (a.width ψ • (-KC.I * difZ u x (arr2 1 0)))
    ((-z * K.sin ψ) • u x - (2 * K.cos ψ) • p)
    ((z * K.cos ψ) • u x - (2 * K.sin ψ) • p)
    k

/-- Even symbol in normalized coordinates, multiplier. -/
def cap (t D : K) (u : Y → KC) (x : Y) : KC :=
  (tap t).tap (x 0 / D) • u x

/-- Its log-frequency derivative through the change of scale. -/
def edge (t D : K) (u : Y → KC) (x : Y) : KC :=
  let v := (tap t).tap (x 0 / D)
  (v-v^2) • u x

end Piper
end

variable [Request] [Design] [Block] [Loom]

/-- A single excitation. The final three options are for ordinary cells:
* varying the external field proportionally, modulo a constant,
* the difference between level shift and static probe,
* a compensated change of energies. -/
inductive Tune where
  | tap (i : Clr) (t : K)
  | odd (i : Clr) (k : Fin 4)
  | sky
  | hush
  | shove (δ : K)

def Stem.skyMean (s : Stem) : K :=
  integralZ circleZ fun ψ => s.W (lon s.can.frm ψ 0)

open Classical

namespace Tune

def Fits (C : Canopy) : Tune → Prop
  | .tap i t => C.Active i ∧ t ≲ₖ[haze] 1
  | .odd i _ => C.Pin i
  | .shove _ => C.Active 1 ∧ C.Active 2
  | _ => True

def vocal : Tune → Bool
  | .tap .. | .odd .. | .hush => true
  | _ => false

def call (C : Canopy) (i : Clr) : Tune → Call
  | .tap j t => if |C.flag i| = |C.flag j| then Piper.tap t else 0
  | .odd j k => if |C.flag i| = |C.flag j| then Piper.odd k else 0
  | .hush => Piper.tap 0
  | _ => 0

structure Play [Chime] (C : Canopy) (r : ℝ) (ell : K) (t : Tune) (χ : Signal) : Prop where
  fits : t.Fits C
  broad : t.vocal = true → BroadAt r χ
  rings : t.vocal = true → ∀ i, C.Active i →
    (t.call C i).Rings χ ⟨C.frm, C.τ i, C.impact i⟩ ell
  gentle : t.vocal = true → ∀ i, C.Active i → (t.call C i).Gentle

def ears : Tune → Word
  | .shove δ => Pi.single 1 δ - Pi.single 2 δ
  | _ => 0

/-- KT input. -/
def kick [Tide] (s : Stem) (t : Tune) (χ : Signal) : Aux :=
  let a := { (0 : Aux) with y.nu := t.ears }
  match t with
  | .tap .. | .odd .. => { a with y.X := -testCol χ s.X }
  | .sky => { a with y.W := s.W, y.b := s.skyMean }
  | .hush => { a with y.b := 1, y.X := -testCol χ s.X }
  | .shove _ => a

end Tune

namespace Stem

def reply [Through] [Tide] (s : Stem) (primary : Bool) (t : Tune) (χ : Signal) : Aux :=
  s.back primary false (t.kick s χ)

/-- Equivalent gradient forcing with external parameter directions eliminated.
Only W, b parameter changes are allowed here. -/
def blow (s : Stem) (a : Aux) : Sheaf :=
  a.y.X - fun w => mADens (fun n => ((a.y.W n - a.y.b : K) : KC)) (s.X w)

end Stem

namespace Seat

variable (s : Seat)

/-- Right hand side for the exact linearization in chart coordinates,
for arbitrary energy and packet inputs. -/
def coded (z : Vars) (e : Word) (P : Sheaf) : Vars :=
  s.rows (s.atZ z) P + { (0 : Vars) with nu := e }

/-- Membrane-probe forcing in the even sector. -/
def peal (i : Clr) (t : K) : Vars :=
  let hit j := s.Active j ∧ |s.flag j| = |s.flag i|
  let u := s.base.u
  let D j h := (s.bowl s.base j h).D
  let cap j h ψ := Piper.cap t (D j h ψ) (u j h ψ)
  let edge j h ψ := Piper.edge t (D j h ψ) (u j h ψ)
  let width j h ψ := -(s.base.m j h ψ / s.base.f j h ψ) *
    (kip2 (u j h ψ) (edge j h ψ)).re
  { (0 : Vars) with
    m := fun j => if hit j then fun h ψ => -(kip2 (u j h ψ) (cap j h ψ)).re else 0
    u := fun j => if hit j then fun h ψ => -across (u j h ψ) (cap j h ψ) else 0
    f := fun j => if hit j then fun h ψ =>
      width j h ψ - integralZ circleZ (width j h) else 0 }

def bow (i : Clr) (k : Fin 4) : Vars :=
  { (0 : Vars) with
    u := fun j =>
      if s.Active j ∧ |s.flag j| = |s.flag i| then
        fun h ψ => -Piper.bowed k (s.bowl s.base j h) ψ (s.base.u j h ψ)
      else 0 }

/-- Right hand side at principal order. -/
def strike (t : Tune) : Vars :=
  match t with
  | .tap i v => s.peal i v
  | .odd i k => s.bow i k
  | .sky =>
    let w ψ := s.W (lon 1 ψ 0)
    { (0 : Vars) with
      m := fun j => if s.Active j then fun _ ψ => integralZ circleZ w - w ψ else 0 }
  | .hush => 0
  | .shove _ => { (0 : Vars) with nu := t.ears }

end Seat

/-! ## Reading probe responses -/

namespace Piper

/-- A reference chart for reading the probe responses at a cell.
The detuning scores are normalized using `freq`, the rescaled frequency.
The displacement scores test against diagonal coefficients `factor`.
The density profile used for the leading detuning response has wave
function `u`; different species resolve different scales of the probe. -/
structure Reed where
  freq : Word
  factor : GeoVec
  D : Word
  u : Clr → Y → KC
  M : K

namespace Reed

variable (R : Reed) (C : Canopy)

/-- Separation conditions on a table of thresholds. Species are ordered
from narrow to broad in each chamber. -/
structure Spaced (table : Word) : Prop where
  large : 10^50 ≤ R.M
  freq {i} : C.Active i → Price (-1) (R.freq i) ∧ Low 0 (R.freq i)
  factor {i} : C.Pin i → ∀ k, R.factor i k ≐ₖ 1
  band {i} : C.Active i → PhaseBand 0 0 (R.u i)
  unit {i} : C.Active i → kip2 (R.u i) (R.u i) = 1
  bound {i} : C.Active i → ∀ y, (1 + Cart.size y)^10 * (R.u i y).abs ≤ R.M
  soft {i} : C.Active i → table i ≲ₖ[haze] 1
  slow {i j} : C.Active i → C.Active j → |C.flag i| = |C.flag j| → i ≤ j →
    |table j / R.D i| ≤ (R.M^20)⁻¹
  fast {i j} : C.Active i → C.Active j → |C.flag i| = |C.flag j| → j < i →
    R.M^20 ≤ |table j / R.D i|
  limited : R.M ≲ₖ 1
  few {i} : C.Active i → {j | |C.flag i| = |C.flag j|}.ncard ≤ 7

/-- Direct reading at an even probe. -/
def listen (i j : Clr) (t : K) : K :=
  if |C.flag i| = |C.flag j| then
    (kip2 (R.u i) (cap t (R.D i) (R.u i))).re
  else 0

/-- Criteria on two arrays of scores, detuning and displacement. -/
structure Clear (t : Tune) (v : Word) (g : GeoVec) : Prop where
  detuning {i} : C.Active i →
    match t with
    | .tap j a => v i - R.listen C i j a ≺ₖ 1
    | .sky => v i * K.sqrt K.logSize ≲ₖ[haze] 1
    | _ => High 0 (v i)
  displacement {i} : C.Pin i → ∀ k,
    match t with
    | .odd j l => g i k - (if i = j ∧ k = l then R.factor i k else 0) ≺ₖ 1
    | _ => High 0 (g i k)

/-- Exact scores read in the KT system. -/
def sound (ell : K) (t : Tune) (a : Aux) : Prop :=
  R.Clear C t (fun i => ell^2 * a.y.nu i / R.freq i) (ell • a.geo)

/-- Principal scores read in the envelope coordinates. -/
def notes (s : Seat) (t : Tune) (y : Vars) : Prop :=
  R.Clear s.board t (fun i => y.nu i / R.freq i)
    (fun i => s.base.energy i • y.geo i)

end Reed
end Piper

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
