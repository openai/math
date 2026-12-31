module

public import Mathlib.Tactic.IrreducibleDef
public import OAI.Analysis.Harmonic.SolidHarmonic.HarmonicJets
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.Magnitude
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Definition
public import OAI.Analysis.AsymptoticField.VectorRepresentatives

/-! # Harmonic jets in nearly-internal calculus

These are the Col counterparts of definitions in `SolidHarmonic.HarmonicJets`.
We work in unit coordinates in defining evaluation and readings;
`cin` and `cout` handle rescaling.

As with other lifts to Col, some of these definitions are only meant
to be used on appropriate domains (e.g. evaluating an exterior jet
at a nonzero point, or reading coefficients from a velocity
nearly-internal on a neighborhood of the kernel support).
-/

open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

@[expose] public noncomputable section

namespace SolidHarmonic

open AsymptoticField
open scoped FastNormed FastVector FastRealJet FastCol

namespace FastVJet

variable [Scale] {d : ℕ}

fast_space 𝓡 (Col (SolidHarmonic.VJet d))

end FastVJet

open scoped FastVJet

namespace VJet

/-! ## Evaluation -/

/-- Regular potential. -/
irreducible_def cpotential [Scale] {d : ℕ} (j : Col (VJet d)) (x : AsymptoticVector3) : 𝓡 :=
  DCol.lift (fun i => (reprSeq j i).potential (WithLp.toLp 2 (reprSeq x i)))

/-- Regular velocity. -/
irreducible_def ceval [Scale] {d : ℕ} (j : Col (VJet d))
  (x : AsymptoticVector3) : AsymptoticVector3 :=
  fun k => DCol.lift (fun i => (reprSeq j i).eval (WithLp.toLp 2 (reprSeq x i)) k)

/-- Exterior potential (set to zero at the origin). -/
irreducible_def couterPotential [Scale] {d : ℕ} (j : Col (VJet d)) (x : AsymptoticVector3) : 𝓡 := by
  classical
  exact if x = 0 then 0
    else DCol.lift (fun i => (reprSeq j i).outerPotential (WithLp.toLp 2 (reprSeq x i)))

/-- Exterior velocity (set to zero at the origin). -/
irreducible_def couter [Scale] {d : ℕ} (j : Col (VJet d))
  (x : AsymptoticVector3) : AsymptoticVector3 := by
  classical
  exact if x = 0 then 0
    else fun k => DCol.lift (fun i => (reprSeq j i).outer (WithLp.toLp 2 (reprSeq x i)) k)

/-! ## Transfer -/

section
variable [Scale] {d : ℕ}

def ccut (e : ℕ) : Col (VJet d) →L[𝓡] Col (VJet e) :=
  actCLM _ _ (fixed (cut e))

def cscale (r : 𝓡) : Col (VJet d) →L[𝓡] Col (VJet d) :=
  actCLM _ _ (DCol.lift fun i => scale (reprSeq r i))

def cscaleOut (r : 𝓡) : Col (VJet d) →L[𝓡] Col (VJet d) :=
  r⁻¹ ^ 3 • cscale r⁻¹

def ctranslate (p : AsymptoticVector3) : Col (VJet d) →L[𝓡] Col (VJet d) :=
  actCLM _ _ (DCol.lift fun i => translate (WithLp.toLp 2 (reprSeq p i)))

def ctranslateOut (p : AsymptoticVector3) : Col (VJet d) →L[𝓡] Col (VJet d) :=
  actCLM _ _ (DCol.lift fun i => translateOut (WithLp.toLp 2 (reprSeq p i)))

def cdown (n : 𝓡) (p : AsymptoticVector3) : Col (VJet d) →L[𝓡] Col (VJet d) :=
  n⁻¹ • (cscale n⁻¹).comp (ctranslate p)

def cup (n : 𝓡) (p : AsymptoticVector3) : Col (VJet d) →L[𝓡] Col (VJet d) :=
  n • (ctranslateOut (-p)).comp (cscaleOut n)

end

/-! ## Reading -/

inductive Reader
  | ball
  | shell

namespace Reader

def realKernel (s : Reader) (d : ℕ) : R3 → R3 →L[ℝ] VJet d :=
  match s with
  | ball => fitKernel d
  | shell => outKernel d

section
variable [Scale]

/-- Domains strictly inside the ball and shell; these give enough room for the kernels. -/
def domain : Reader → Set AsymptoticVector3
  | ball => {x | clen x < 4 / 5}
  | shell => {x | 21 / 20 < clen x ∧ clen x < 39 / 20}

def lifted (s : Reader) (d : ℕ) (x : AsymptoticVector3) : Col (R3 →L[ℝ] VJet d) :=
  DCol.lift fun i => s.realKernel d (reprSeq (toVc.symm x) i)

def kernel (s : Reader) (d : ℕ) (x : AsymptoticVector3) : AsymptoticVector3 →L[𝓡] Col (VJet d) :=
  (actCLM _ _ (s.lifted d x)).comp toVc.symm.toContinuousLinearEquiv.toContinuousLinearMap

end

/-- Unit readings (regular coefficients from ball, exterior from shell). -/
irreducible_def apply (lemma := apply_eq) [Scale] (s : Reader) (d : ℕ)
    (v : AsymptoticVector3 → AsymptoticVector3) : Col (VJet d) :=
  spaceIntegral fun x => s.kernel d x (v x)

end Reader

variable [Scale]

abbrev cball := Reader.ball.domain

abbrev cshell := Reader.shell.domain

def cin (d : ℕ) (readRadius normRadius : 𝓡)
    (v : AsymptoticVector3 → AsymptoticVector3) : Col (VJet d) :=
  cscale (normRadius / readRadius) (Reader.ball.apply d (fun x => v (readRadius • x)))

def cout (d : ℕ) (readRadius normRadius : 𝓡)
    (v : AsymptoticVector3 → AsymptoticVector3) : Col (VJet d) :=
  cscaleOut (normRadius / readRadius) (Reader.shell.apply d (fun x => v (readRadius • x)))

end VJet

end SolidHarmonic

end

end OAI.Analysis.Harmonic
