module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.Analysis.Calculus.JetBounds.Definition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Base

/-! # Scalar-register interface

See Paper I §27 ("Storage and erasure of scalar packets"). The cell-space
Gaussian dipole `template` serves as the nominal profile. Reading its second
component near (.5,0,.01) distinguishes signs and is sensitive to translations
and to viscosity. The actual neutral profile is calibrated to the kinematic
cycle; `template` and `readChi` are fixed targets for this calibration.

* `Register`: represents scalar `read W` on packet W; its canonical copy
  has data proportional to `profile`. We use the sup norm in cell coordinates.
  For limiting arguments even with rough data, the reading is extended boundedly
  beyond the class of smooth solenoidal packets.
* `Dock`, `WashKit`: general wash vocabulary (copy, merge, erase). An ordinary,
  centered wash projects to the register, times a fixed `gain` close to one.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set
open scoped ComplexConjugate

namespace VorticityPreparation.LocalizedVorticity
open scoped FastNormed FastVector

def axial (x : R3) : R3 := !₂[0, -x 2 / 2, x 1 / 2]

/-- Vortex ring along the first axis: curl of the standard heat kernel
at unit time times the first basis vector. The packet model, up to a
small error. -/
def template (x : R3) : C3 := ofRealVec ℂ (gaussianKernel (1 : ℝ) x • axial x)

def chiBump (t : ℝ) : ℝ := expNegInvGlue (1 - (1000 * t) ^ 2)

def chiRaw (x : R3) : ℝ :=
  chiBump (x 0 - 0.5) * chiBump (x 1) * chiBump (x 2 - 0.01)

def chiNorm : ℝ := ∫ x, chiRaw x * (template x 1).re

def chi (x : R3) : ℝ := chiRaw x / chiNorm

/-- Limiting readout, normalized by `readChi template = 1`. -/
def readChi (W : VF) : ℂ := ∫ x, (chi x : ℂ) * W x 1

def readCost : ℝ := 10 * (1 + ∫ x, |chi x|)

/-- In a good register:
* `profile` is a real reference-shape packet in cell coordinates,
  normalized to have `readChi` and `read` both 1;
* `read` is a real-preserving linear functional for reading
  general shapes as multiples of this one;
* `gain` accounts for the near-neutral multiplier in storage. -/
structure Register where
  profile : VF
  read : VF →ₗ[ℂ] ℂ
  gain : ℝ

instance : Inhabited Register := ⟨⟨0, 0, 0⟩⟩

structure Register.Good (r : Register) (N : ℝ) : Prop
    extends IsPacket (N ^ (0.07 : ℝ)) r.profile where
  real (x) : conjVec (r.profile x) = r.profile x
  bd : SupLe r.profile 10
  jets : JetBoundOn 2 1 1 r.profile univ N
  jet_close : JetBoundOn 6 1 1 (r.profile - template) univ (N ^ (-10 : ℝ))
  read_profile : r.read r.profile = 1
  fixed : readChi r.profile = 1
  read_conj (W) : r.read (fun x => conjVec (W x)) = conj (r.read W)
  read_bd {W : VF} {A : ℝ} : SupLe W A → ‖r.read W‖ ≤ readCost * A
  read_close {W : VF} {A : ℝ} (h : Continuous W) (hb : SupLe W A) :
    ‖r.read W - readChi W‖ ≤ N ^ (-10 : ℝ) * A
  gain_close : |r.gain - 1| ≤ N ^ (-10 : ℝ)

/-! ## The wash lattice and its input ports

At a sink on the active lattice (spacing P; transverse coordinates on the 4P
sublattice), one can feed a packet at the sink itself, two merge offsets, or
either of the first-coordinate split faces. A packet on the face yields
outputs at both adjacent sinks. One other port is for erasure.
-/

def Wash.Grid (P a : ℝ) : Prop := ∃ k : ℤ, a = P * k

structure LatticePoint (P : ℝ) (s : R3) : Prop where
  grid (i : Fin 3) : Wash.Grid P (s i)

structure WashSink (P : ℝ) (s : R3) : Prop extends LatticePoint P s where
  transverse (i) : i ≠ 0 → Wash.Grid (4 * P) (s i)

inductive Dock
  | center | left | right | leftFace | rightFace | erase
  deriving DecidableEq, Inhabited

namespace Dock

/-- Offset from a sink to the center of the input packet, in cell units. -/
def offset (d : Dock) (P : ℝ) : R3 :=
  match d with
  | .center => 0
  | .left => (-P / 5) • unitVec 0
  | .right => (P / 5) • unitVec 0
  | .leftFace => (-P / 2) • unitVec 0
  | .rightFace => (P / 2) • unitVec 0
  | .erase => P • unitVec 1

def keeps (d : Dock) : Finset Dock :=
  match d with
  | .erase => ∅
  | .leftFace | .rightFace => {.leftFace, .rightFace}
  | _ => {d}

def flipX (x : R3) : R3 :=
  !₂[-x 0, x 1, x 2]

/-- Limiting readout seen from this port; probes slightly to the
right of the input center (to the left for the right split face).
The value for erasure is a placeholder (no output). -/
def tap (d : Dock) (W : VF) : ℂ :=
  readChi (if d = .rightFace then W ∘ flipX else W)

end Dock

/-- Predicted output: each kept port multiplies the canonical profile by
its calibrated scalar. The operator index is the port seeing the input. -/
structure WashKit extends Register where
  scalar : Dock → VF →ₗ[ℂ] ℂ

instance : Inhabited WashKit := ⟨⟨default, 0⟩⟩

structure WashKit.Good (k : WashKit) (N : ℝ) : Prop extends Register.Good k.toRegister N where
  center (W) : k.scalar .center W = k.gain * k.read W
  conj_eq (d W) : k.scalar d (fun x => conjVec (W x)) = conj (k.scalar d W)
  bound (d) {W : VF} {A : ℝ} :
    SupLe W A → ‖k.scalar d W‖ ≤ readCost * A
  close (d) {W : VF} {A : ℝ} (h : Continuous W) (hb : SupLe W A) :
    ‖k.scalar d W - d.tap W‖ ≤ N ^ (-10 : ℝ) * A

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
