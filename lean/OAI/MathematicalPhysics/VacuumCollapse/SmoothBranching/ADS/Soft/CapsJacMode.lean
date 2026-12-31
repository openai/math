module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraTensors

/-!
# Free-mode conventions for the reversal

* `eyeEl`, `eyeMag`: electric and magnetic Weyl of a mode,
  with the past-time convention. `eyeOne`, `eyeMix` are
  packaged in the real CEFE format.
* `basis`, `note`: spatial TT basis and cylinder free wave.
* `mix`, `mixAt`, `hear`, `audible`, `net`: synthesis and
  analysis at medium frequencies. In particular,
  `audible t x` uses the spatial pairing while
  `net x` uses the spacetime pairing.

The action electric scale and these definitions coordinate the
normalization (unit spatial norm for `basis`, and no further volume
or amplitude factor between these modes, the Weyl data, and the
oscillator data labeling free solutions).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Micro Years Wave.WStable CEFE
open scoped Real Matrix
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

/-! ## Free Weyl fields -/
def reverseFor : Sense → CM 3 → CM 3
  | .pos => fun g => g.map (starRingEnd ℂ)
  | .neg => id

def eyeEl (i : Tone) (p : ESU) : CM 3 :=
  reverseFor i.1 (TT.electric (graviton i.2.fock) (-p.1, p.2))

def eyeMag (i : Tone) (p : ESU) : CM 3 :=
  -reverseFor i.1 (TT.magnetic (graviton i.2.fock) (-p.1, p.2))

/-- Encode electric and magnetic data as rescaled curvature.
For `F` the curvature, the 0a slots (mixed pairs) have boost −E
and rotation −B; the bc slots (positive cyclic spatial pairs) have
boost −B and rotation E. Used with symmetric trace-free data. -/
def packEye (E B : Mat 3 3) : Two LorAlg :=
  (fun j => (-E.col j, -B.col j), fun j => (-B.col j, E.col j))

def eyeOne (i : Tone) (c : ℂ) (p : ESU) : Two LorAlg :=
  packEye ((c • eyeEl i p).map Complex.re) ((c • eyeMag i p).map Complex.re)

/-! ## Basis -/

/-- Electric amplitude at frequency n. -/
def elAmp (n : ℕ) : ℝ :=
  Action.electricScale * Real.sqrt ((n : ℝ) ^ 3 - n)

/-- Spatial TT profile in a single sense. -/
def basisFn (i : Tone) (q : S3) (j : WaveIx) : ℂ :=
  if j.1 = i.1 then eyeEl i (0, q) j.2.1 j.2.2 / elAmp i.vol else 0

/-- Spatial basis field. -/
def basis (i : Tone) : SField WaveIx :=
  scoeff (basisFn i)

attribute [irreducible] basis

def beat (i : Tone) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * i.freq * t)

def oneAt (t : ℝ) (i : Tone) : SField WaveIx :=
  beat i t • basis i

variable [Request] [Design] [Moment]

def ringKey (i : Tone) : ℤ :=
  -i.freq * ⌊Yradius⌋

/-- Free wave, with the given spatial data at zero. -/
def note (i : Tone) : Wave :=
  (Real.sqrt Yperiod : ℂ) • RM.inject (ringKey i) (basis i)

attribute [irreducible] note

/-! ## Superpositions and analysis -/

/-- Synthesize both signs and take real part. -/
def eyeMix (x : Tune) (p : ESU) : Two LorAlg :=
  ∑ i, eyeOne i.tone (x i) p

variable {I : Type}

/-- Finite synthesis. -/
def player (v : Cal → Arr I) : Tune →ₗ[ℂ] Arr I where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    change _ = c • _
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Coefficients by pairing, conjugating the mode. -/
def pickup (v : Cal → Arr I) : Arr I →ₗ[ℂ] Tune where
  toFun x := WithLp.toLp 2 fun i => pair (v i) x
  map_add' _ _ := by ext; exact pair_add_right ..
  map_smul' _ _ := by ext; exact pair_smul_right ..

def mix : Tune →ₗ[ℂ] Wave := player fun i => note i.tone

def mixAt (t : ℝ) : Tune →ₗ[ℂ] SField WaveIx :=
  player fun i => oneAt t i.tone

def hear (t : ℝ) : SField WaveIx →ₗ[ℂ] Tune :=
  pickup fun i => oneAt t i.tone

def net : Wave →ₗ[ℂ] Tune := pickup fun i => note i.tone

def audible (t : ℝ) : Wave →ₗ[ℂ] Tune :=
  hear t ∘ₗ LinearMap.proj t ∘ₗ atTime

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
