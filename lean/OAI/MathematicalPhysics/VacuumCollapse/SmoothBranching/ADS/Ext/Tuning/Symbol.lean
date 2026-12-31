module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning.Conditions
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Oscillator windows and symbols for a tone packet

Here are explicit prescriptions for vacuum and optical inversion.
These use the nominal metric only.

A nonzero label in use is either
* a mask label, with zero carrier component: this oscillates
  on the mask scale or somewhat faster; its covector is along time; or
* a hard label, with a nonzero carrier component/excitation.
  Its covector is determined to leading order by that component;
  we **ignore** the mask component, both in the model and in the
  inversion multipliers themselves. Thus all hard labels on the
  same "ray" (differing only by mask component) share the same
  multiplier, allowing preservation of the song.

All model covectors are timelike on the face. For vacuum, the
window is the identity chart, everything virtual. On the optical
side, the divisor is nonzero throughout a neighborhood of the
nominal cone (again, on the face).

We regularize denominators to get smooth formulas globally.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Classical
open scoped Matrix
variable [Zoom] [Request] [Design] [Forecast]

abbrev Label := Clock Key

/-- Collapsing a label to its "ray". -/
def ray (j : Label) : Label :=
  if back j = 0 then j else roll 0 (back j)

def time : K4 := Pi.single 0 1

namespace Scene

variable (s : Scene)

/-- Frequency, in cycles. May be signed. -/
def freq (j : Label) : K :=
  if back j = 0 then s.scale.mask * j 0 else s.scale.hard / s.scale.delta

/-- Angular frequency. -/
def omega (j : Label) : K := 2 * K.pi * s.freq j

def speed (j : Label) : ℝ := - Classical.epsilon (fun v => ExactPrice v (s.freq j))

/-- Normalized model covector. -/
def p (j : Label) (x : K4) : K4 :=
  if back j = 0 then time else s.carrier x (back j)

/-- Actual normalized covector. -/
def k (j : Label) (x : K4) : K4 :=
  if back j = 0 then time
  else s.carrier x (back j) + (s.scale.mask * j 0 / s.freq j) • time

def wave (j : Label) (x : K4) : KC :=
  waveZ j (s.shift x)

def sq (j : Label) (x : K4) : K :=
  s.quad x (s.p j x)

def metric : MF := fun x => Matrix.of fun a b => (s.nom x a b : KC)

end Scene

/-- Bump at scale `mon r` around zero. -/
def bump (r : ℝ) (t : K) : K :=
  K.smoothTransition (2 - (mon (-r) * t) ^ 2)

/-- Modified inverse, taming values smaller than the scale. -/
def tameInv (r : ℝ) (t : K) : K :=
  t * (t ^ 2 + mon (2 * r) * bump r t)⁻¹

variable (d : Page) (s : Scene)

/-! ## Frequency and face -/

structure InRange (j : Label) : Prop where
  ne : j ≠ 0
  price : Price (-d.s 135000) j
  carrier : Price (-d.s 120000) (back j)

structure OnFace (j : Label) (x : K4) : Prop where
  exact : ExactPrice 0 (s.p j x)
  timelike : s.sq j x < 0
  low : Low (d.s 11000) (s.sq j x)

/-! ## Vacuum data -/

def iq (j : Label) (x : K4) : K :=
  tameInv (d.s 12000) (s.sq j x)

def v (j : Label) (x : K4) : K4 :=
  iq d s j x • ((s.nom x)⁻¹ *ᵥ s.p j x)

def vec (p : K4) : Fin 4 → KC := fun i => (p i : KC)

def cut (j : Label) (x : K4) (y : KM) : KM :=
  SW.cut (vec (s.p j x)) (vec (v d s j x)) y

def virtual (j : Label) (x : K4) (f : KM) : KM :=
  ((s.omega j : KC) ^ 2 * Raw.vol s.metric x)⁻¹ •
    SW.virtual (s.metric x) (vec (s.p j x)) (vec (v d s j x)) (iq d s j x) f

def horn : Axis.Horn Key where
  C := .localOp (cut d s)
  T := .localOp (virtual d s)

def window (j : Label) : Axis.Window where
  secular := false
  fee := d.s 50000
  rate := d.s 160000
  speed := s.speed j
  S := {x | OnFace d s j x}
  chart := id
  scale := 1
  e := s.wave j
  n := s.omega j
  k x := vec (s.k j x)
  m := s.metric
  u x := (s.metric x)⁻¹
  p x := vec (s.p j x)
  v x := vec (v d s j x)
  vol := Raw.vol s.metric
  h := 0
  amp := 1
  b := 1
  rail _ := none
  socket := 1
  taper := 1
  fine := 1
  fineTT := 1

def plan : Axis.Plan Key where
  Λ := {z | Price 0 z}
  range := {j | InRange d j}
  face j := {x | OnFace d s j x}
  windows j := {window d s j}
  extra _ := True

/-! ## Optical symbols -/

open Avg

def cap (P : K4) : K := bump (-d.s 1000) (P ⬝ᵥ P)

def rad (P : K4) : K := tameInv (d.s 1000) (P ⬝ᵥ P)

/-- Device works near the nominal cone. -/
def zone : Port :=
  {z | Price (d.s 14000) (s.quad z.1 z.2)}

def χ : OH :=
  fun z => (cap d z.2 * bump (d.s 16000) (rad d z.2 * s.quad z.1 z.2) : K)

def divisor (j : Label) (x P : K4) : K :=
  s.p j x ⬝ᵥ ((s.nom x)⁻¹ *ᵥ P)

def focus (P : K4) (D : K) : K :=
  cap d P * rad d P * D * tameInv (d.s 20000) (rad d P * D ^ 2)

/-- Optical primitive multiplier. -/
def response (j : Label) : OH :=
  fun z => (KC.I * (s.omega j : KC) * 2)⁻¹ * (focus d z.2 (divisor s j z.1 z.2) : KC)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning
