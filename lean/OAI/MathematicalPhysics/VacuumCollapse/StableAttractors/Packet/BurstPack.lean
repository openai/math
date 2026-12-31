module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonScales
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Packet profiles for the incoming radiation

See EClip, EBirth. We work directly with actual profile functions,
using these in place of a word calculus. Coordinates comoving
(z, y₁, y₂). Complex data; the branch has **negative**
longitudinal frequency under positive-exponential synthesis.

This file contains the profile classes (`Packed` and `Roll`) and
the structural conditions (`Shape`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K H)

def cis (x : ℝ) : ℂ := Complex.exp (Complex.I * x)

/-- Dust **relative** to a variable scale; no lower bound on the scale. -/
def Dust {E : Type} [Norm E] (x : ℋ E) (A : ℋ ℝ) : Prop :=
  ∀ b : ℝ, K.g.Dom x (A * K.val ^ b)

variable [Epoch]

/-! ## Lattice

Large auxiliary torus, finite grid used both in defining band support
and for actual synthesis e.g. when emitting the packet.
-/

namespace Net

/-- Spatial or frequency index. -/
abbrev Key := Fin 3 → ℤ

/-- Radius parameter; period 2π times this. -/
def rad : ℋ ℝ := K.val ^ (3 * Ep.p)

/-- Number of nodes is 2 m + 1 along each axis. -/
def m : ℋ ℤ := ⌈K.val ^ (8 * Ep.p)⌉

def line : ℋ (Finset ℤ) := Finset.Icc (-m) m

def keys : ℋ (Finset Key) := Fintype.piFinset (fun _ => line)

variable [Cur]

def step (j : ℤ) : ℝ :=
  2 * Real.pi * rad * j / (line.card : ℝ)

def loc (k : Key) : X 3 :=
  fun i => step (k i)

def eta (k : Key) : X 3 :=
  fun i => (k i : ℝ) / rad

def plane (k : Key) (x : X 3) : ℂ :=
  cis (dotProduct (eta k) x)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Discrete Fourier analysis. -/
def ft (f : X 3 → E) (k : Key) : E :=
  (keys.card : ℝ)⁻¹ • ∑ l ∈ keys, plane (-k) (loc l) • f (loc l)

/-- Synthesis with grid frequencies (argument not restricted to grid). -/
def synth (v : Key → E) (x : X 3) : E :=
  ∑ k ∈ keys, plane k x • v k

end Net

/-! ## Parcel geometry -/

/--
Metadata of a single birth relevant to packet profile classes.
-/
structure Parcel where
  /-- Nominal absolute value of longitudinal frequency. -/
  tone : ℝ
  /-- A large subpower support allowance. -/
  width : ℝ
  ribbon : Bool
  /-- Ribbon input label. -/
  label : X 3
  /-- Ribbon waist scale. -/
  waist : ℝ
  /-- Phase; zero for slow packets. -/
  phase : X 3 → ℝ
deriving Inhabited

namespace Parcel

variable (p : Parcel)

/-- Locality region for profiles. -/
def box : Set (X 3) := {x | ‖x‖ ≤ 4 * p.width}

/-- Slow packet. -/
def slow (N W : ℝ) : Parcel :=
  ⟨N, W, false, 0, 1, fun _ => 0⟩

variable [Cur]

/-- Derivative caps on the demodulated envelope. -/
def caps : X 3 :=
  if p.ribbon then X.cons Ep.RI (fun _ => p.waist⁻¹)
  else 1

def win : ℝ := p.waist ^ (0.9 : ℝ)

/-- Smaller region, to use for exact support conditions. -/
def cage : Set (X 3) :=
  {x | ‖x‖ ≤ p.width ∧ p.width⁻¹ ≤ ‖X.tail x‖ ∧
    (p.ribbon = true →
      |x 0 - p.label 0| ≤ 0.9 * Ep.shutter ∧
      ‖X.tail (x - p.label)‖ ≤ p.win)}

def bell (x : ℝ) : ℝ :=
  Real.smoothTransition (100 * (1 - x ^ 2))

def cubeBell {n : ℕ} (w : ℝ) (x : X n) : ℝ :=
  ∏ i, bell (x i / w)

/-- Cutoff to the cage (for parcels satisfying `Shape`). -/
def cut (x : X 3) : ℝ :=
  cubeBell p.width x *
    (1 - cubeBell (2 * p.width⁻¹) (X.tail x)) *
    if p.ribbon then
      bell ((x 0 - p.label 0) / (0.9 * Ep.shutter)) *
      cubeBell p.win (X.tail (x - p.label))
    else 1

/-- Multiply by the cutoff, e.g., to discard values outside the cage after synthesis. -/
def sealAt {E : Type} [SMul ℝ E] (f : X 3 → E) (x : X 3) : E :=
  p.cut x • f x

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Demodulate, to see e.g. the transverse-scale envelope of a ribbon. -/
def peel (f : X 3 → E) (x : X 3) : E :=
  cis (-p.phase x) • f x

/-- Analysis with cutoff. -/
def hear (f : X 3 → E) (k : Net.Key) : E :=
  Net.ft (p.sealAt f) k

/-- Frequencies used for synthesis after applying symbols. -/
def band : Finset Net.Key :=
  Net.keys.filter fun k =>
    |-(Net.eta k 0) / p.tone - 1| ≤ 0.05 ∧
    ‖Net.eta k‖ ≤ H.val ^ (6 : ℕ)

end Parcel

/--
Heart, where a profile's values can be significant. The heart is smaller
than the cage (with shape hypotheses, in the regime of interest).
`off`: inverse-width scale is small compared with the distance to the axis
of zero transverse coordinate — useful in getting angular shell support.
-/
structure Heart (p : ℋ Parcel) (x : ℋ (X 3)) : Prop where
  small (n : ℕ) : Ev (n * ‖x‖ ≤ p.width)
  off (n : ℕ) : Ev (n ≤ ‖X.tail x‖ * p.width)
  shutter (h : Ev (p.ribbon = true)) (n : ℕ) :
    Ev (|x 0 - p.label 0| ≤ (0.85 + (n + 1 : ℝ)⁻¹) * Ep.shutter)
  ribbon (h : Ev (p.ribbon = true)) :
    K.g.Dom (X.tail (x - p.label)) (Ep.diffB * p.waist)

/-- Band condition on longitudinal frequency. -/
def Tuned (p : ℋ Parcel) (l : ℋ ℝ) : Prop :=
  ∀ n : ℕ, Ev (|-l / p.tone - 1| ≤ 0.02 + (n + 1 : ℝ)⁻¹)

/-! ## Profile classes -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/--
Profile class at amplitude A.

* Symbol estimates for the **envelope**.
* Values (locally) are relative dust outside the heart.
* Grid Fourier coefficients, using cutoff but **not** peeling,
  are relative dust outside the longitudinal 2% band (with infinitesimal leeway).

The conditions use germs at box points; even `hear` only needs values
there (with `Shape`).
-/
structure Packed (p : ℋ Parcel) (f : ℋ (X 3 → E)) (A : ℋ ℝ) : Prop where
  env (x : ℋ (X 3)) (hx : Ev (x ∈ p.box)) :
    K.g.Sym ⊤ (p.peel f) x p.caps A
  tail (x : ℋ (X 3)) (hx : Ev (x ∈ p.box)) (_ : ¬ Heart p x) :
    Dust (f x) A
  narrow (k : ℋ Net.Key) (hk : Ev (k ∈ Net.keys))
      (_ : ¬ Tuned p (Net.eta k 0)) :
    Dust (p.hear f k) A

/-- Spacetime profile class at a time t; c is the comoving time derivative cap. -/
structure Roll (p : ℋ Parcel) (f : ℋ (X 4 → E)) (t c A : ℋ ℝ) : Prop where
  loc (x : ℋ (X 3)) (hx : Ev (x ∈ p.box)) : UCAt ⊤ f (X.cons t x)
  tower (j : ℕ) :
    Packed p (fun x => pds (List.replicate j (0 : Fin 4)) f (X.cons t x))
      (A * c ^ j)

/-! ## Structural hypotheses -/

/-- Longitudinal kernel on the finite grid. -/
def kernel [Cur] (m : ℝ → ℝ) (N : ℝ) (j : ℤ) : ℂ :=
  (Net.line.card : ℝ)⁻¹ • ∑ k ∈ Net.line,
    cis ((k / Net.rad) * Net.step j) * (m (-(k / Net.rad) / N) : ℂ)

/-- Radial power multiplier with band cutoff. -/
def radPow (e : ℤ) (r : ℝ) : ℝ :=
  Parcel.bell (10 * (r - 1)) * (Real.sqrt r) ^ e

/-- Structural hypotheses for the profile calculus.
On slow packets require space to absorb the kernels — see `room`.
Ribbons have power-fast frequency, which gives good localization directly. -/
structure Shape (p : ℋ Parcel) : Prop where
  pos : Ev (0 < p.tone)
  width : K.Bd 0 p.width
  wide (n : ℕ) : Ev (n ≤ p.width)
  slow (_ : Ev (p.ribbon = false)) :
    K.Mag 0 p.tone ∧ Ev (p.phase = 0)
  ribbon (_ : Ev (p.ribbon = true)) :
    Heart p p.label ∧
    Ev (H.val⁻¹ ≤ p.waist ∧ p.waist ≤ H.val ^ (-0.7 : ℝ) ∧
      p.tone = (Ep.diffB * p.waist ^ 2)⁻¹)
  phase (x : ℋ (X 3)) : UCAt ⊤ p.phase x
  grad (x : ℋ (X 3)) (i : Fin 3) :
    K.g.Sym ⊤ (pd i p.phase) x p.caps p.tone
  room (_ : Ev (p.ribbon = false)) (e : ℤ)
      (j : ℋ ℤ) (_ : Ev (j ∈ Net.line))
      (_ : ¬ ∀ n : ℕ, Ev (n * |Net.step j| ≤ p.width)) :
    K.Negl (kernel (radPow e) p.tone j)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
