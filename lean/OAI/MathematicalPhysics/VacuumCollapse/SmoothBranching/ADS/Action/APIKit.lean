module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGeometry

/-!
# Action operator interfaces

Data of the Hessian and its reduction to signed half-waves over
the reversal cylinder. Compare ADS `xlocal.6–7`.

* `RawKit`: extraction and raw action coefficients; `rawVar` is the
  variation with these coefficients (using also `opK`).
* `Vac`: empty construction (stationary).
* `Kit` (`KitPt` at a single index): `opK`, `injectU`, `injectV`,
  `regularE`, `opPi`, `opH`, `opB`. Dressed operators at the pump.

The operators are matrices between coefficient arrays.
Conjugation and adjunction exploit real and symmetric structure;
the variation itself uses **bilinear** pairing `cbra`.
For actual real fields this is just real L² pairing.

The unrestricted arrays serve for total definitions; as usual with this
calculus, claims about pairings, integrals, matrix application, etc.
should generally be made only on suitable domains.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Micro Ultra

abbrev StateField := CField Ix.State
abbrev PhaseField := CField Ix.Phase

instance : Swap Ix.State := .trivial
instance : Swap Ix.Phase := .trivial
instance : Swap Ix.a := .trivial

/-! ### Free dispersion and cutoffs -/

/-- Homogeneous cone cutoff, width `a:b` with `0 < a < b`.
We only use on the punctured set. -/
def coneSwitch (a b : ℝ) (s : Sense) (t h : ℝ) : ℝ :=
  if 0 < h then Real.smoothTransition ((b * h - |s.val * t - h|) / ((b - a) * h)) else 0

/-- Dispersion function, flattened near the time axes to avoid the
singularity of spatial frequency there. -/
def freeDisp (s : Sense) (t h : ℝ) : ℝ :=
  let χ := if 0 < h then Real.smoothTransition (4 - |t| / h) else 0
  s.val * t - χ * h

section
variable [Period]

def coneBump (a b : ℝ) : COp WaveIx WaveIx :=
  csp fun s k n => coneSwitch a b s (tau k) n

def opD : COp WaveIx WaveIx :=
  csp fun s k n => freeDisp s (tau k) n

/-- Free pole cutoff. -/
def poleCut : COp WaveIx WaveIx := coneBump 0.0005 0.001

/-- Wide cutoff restricting the Hamiltonian perturbation. -/
def wideCut : COp WaveIx WaveIx := coneBump 0.82 0.91

end

/-! ### Operator data -/

/-- Raw coefficients. See `rawTri`, `rawQuart`. -/
class RawKit where
  projectPhase [Period] : COp Ix.State Ix.Phase
  opEmpty [Period] : COp Ix.State Ix.State
  triCoeff [StagePt] (p : ESU) (a : Ix.a) (i j : Ix.Phase) : ℂ
  quartCoeff (p : ESU) (a b : Ix.a) (i j : Ix.Phase) : ℂ

export RawKit (projectPhase opEmpty triCoeff quartCoeff)

/-- Extraction of connection components. -/
def projectConn [RawKit] [Period] : COp Ix.State Ix.a :=
  ⟨fun q p => projectPhase.get (q.1, .inl q.2) p⟩

/-- Pole data for the empty Hessian. -/
class Vac where
  freeU [Period] : COp WaveIx Ix.State
  freeV [Period] : COp WaveIx Ix.State
  freeE [Period] : COp Ix.State Ix.State

export Vac (freeU freeV freeE)

/-- Dressed operators, at one index. -/
class KitPt where
  /-- Normalized Hessian at pump. -/
  opK : COp Ix.State Ix.State
  /-- Injection. -/
  injectU : COp WaveIx Ix.State
  /-- Dual injection. -/
  injectV : COp WaveIx Ix.State
  /-- Regular part for inversion. -/
  regularE : COp Ix.State Ix.State
  /-- Half-wave operator. -/
  opPi : COp WaveIx WaveIx
  /-- Spatial Hamiltonian. -/
  opH : COp WaveIx WaveIx
  sliceH : ℝ → SOp WaveIx WaveIx
  /-- Lower-order correction. -/
  opB : COp WaveIx WaveIx

export KitPt (opK injectU injectV regularE opPi opH sliceH opB)

/-- Dressed operators (entire experiment). -/
class Kit where
  pt [UIdx] : KitPt

attribute [instance_reducible, instance] Kit.pt

/-- Unflattened wave operator, without lower-order correction. -/
def opPath [Period] [KitPt] : COp WaveIx WaveIx := senseTau - opH

/-! ### Raw action -/

variable [RawKit]

/-- Phase values after extraction. -/
def realizePhase [Period] (v : StateField) : ESU → Ix.Phase → ℂ :=
  toFn (projectPhase v)

def triAt [StagePt] (p : ESU) (x y z : Ix.Phase → ℂ) : ℂ :=
  ∑ a, ∑ i, ∑ j, triCoeff p a i j * x (.inl a) * y i * z j

def quartAt (p : ESU) (x y z w : Ix.Phase → ℂ) : ℂ :=
  ∑ a, ∑ b, ∑ i, ∑ j,
    quartCoeff p a b i j * x (.inl a) * y (.inl b) * z i * w j

def triShuffle {X : Type} (f : X → X → X → ℂ) (x y z : X) : ℂ :=
  f x y z + f y z x + f z x y

def quartShuffle {X : Type} (f : X → X → X → X → ℂ) (x y z w : X) : ℂ :=
  f x y z w + f x z y w + f y z x w +
  f x w y z + f y w x z + f z w x y

attribute [irreducible] triAt quartAt

variable [Period]

/-- Trilinear form: first slot a connection, symmetric last two.
On-diagonal contributes with coefficient `1/2` in the action. -/
def rawTri [StagePt] (v w x : StateField) : ℂ :=
  hintegral cylVol fun p =>
    triAt p (realizePhase v p) (realizePhase w p) (realizePhase x p)

/-- Quartic form: first two slots connections, symmetric in each pair.
On-diagonal contributes with coefficient `1/4` in the action. -/
def rawQuart (v w x y : StateField) : ℂ :=
  hintegral cylVol fun p =>
    quartAt p (realizePhase v p) (realizePhase w p) (realizePhase x p) (realizePhase y p)

attribute [irreducible] rawTri rawQuart

/-- Third derivative at zero. -/
def triThird [StagePt] := triShuffle rawTri

/-- Fourth derivative at zero. -/
def quartFourth := quartShuffle rawQuart

variable [StagePt]

/-- Variation of the regular action (direction `w`). -/
def rawVar [KitPt] (F v w : StateField) : ℂ :=
  cbra w (opK v - F) + triThird v v w / 2 + quartFourth v v v w / 6

def powMatrix (p : ESU) (z : Ix.Phase → ℂ) : Matrix Ix.Phase Ix.Phase ℂ :=
  .of fun i j =>
    triShuffle (triAt p) (unit i) (unit j) z +
    quartShuffle (quartAt p) (unit i) (unit j) z z / 2

/-- Hessian perturbation at the given phase field. -/
def selfEnergy (z : ESU → Ix.Phase → ℂ) : COp Ix.State Ix.State :=
  projectPhase† ⊚ (matrixOp (fun p => powMatrix p (z p)) ⊚ projectPhase)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
