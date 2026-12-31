module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonSense
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonReflection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSwap

/-!
# Spectrum for tensor waves

Conventions on the spatial two-tensor bundle over S³.

Use two commuting degrees. The first, `m`, is the scalar degree of components
in the right-invariant frame. The second, `m'`, is the scalar degree after
reflection of the tensor field. This is equivalently the degree of components
in the left-invariant frame. We will use their average (plus 1) as
frequency magnitude `n`, often called `h`. On the TT space (`|m'-m| = 4`)
this gives exactly the free frequencies of gravitational waves.
For operator analysis one can work off TT on the ambient bundle.

There are signed copies of all these spaces (see `Sense`).
Physical conjugation exchanges the signs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Component index: signed spatial two-tensors. -/
abbrev WaveIx := Sense × Fin 3 × Fin 3

instance : Swap WaveIx := ⟨fun i => (-i.1, i.2), fun i => by simp⟩

abbrev Wave := CField WaveIx

/-! ### Reflections -/

/-- Reflection pullback operator on scalar components. -/
def sreflectOp {I : Type} : Reflection → SOp I I
  | .wall => smirrorOp
  | .inversion => soppositeOp ⊚ smirrorOp

/-- Matrix for pullback of a spatial tensor value at the reflected point.
The matrix is the same for both reflections. -/
def viaWave (q : S3) : Matrix WaveIx WaveIx ℂ :=
  let R := Reflection.rotT q
  .of fun k i =>
    if k.1 = i.1 then R k.2.1 i.2.1 * R k.2.2 i.2.2 else 0

/-- Reflection pullback operator on tensor fields. -/
def sreflectWave (r : Reflection) : SOp WaveIx WaveIx :=
  smatrixOp viaWave ⊚ sreflectOp r

attribute [irreducible] sreflectWave

def reflectWave (r : Reflection) : COp WaveIx WaveIx :=
  fiberOp fun _ => sreflectWave r

/-! ### Spectral multipliers -/

/-- Multiplier in the left-invariant-frame degree and the sign. -/
def leftDegree (f : Sense → ℕ → ℂ) : SOp WaveIx WaveIx :=
  let R := sreflectWave .wall
  R ⊚ (MatOp.diag (fun p => f p.2.1 (S3.deg p.1)) ⊚ R)

/-- Joint-degree multiplier. -/
def jointDegree (f : Sense → ℕ → ℕ → ℂ) : SOp WaveIx WaveIx :=
  ⟨fun q p => (leftDegree (fun s => f s (S3.deg p.1))).get q p⟩

attribute [irreducible] jointDegree

def waveFreq (m m' : ℕ) : ℕ := (m + m') / 2 + 1

/-- Spatial spectral multiplier: sign and spatial frequency magnitude `n ≥ 1`. -/
def sp (f : Sense → ℕ → ℂ) : SOp WaveIx WaveIx :=
  jointDegree fun s m m' => f s (waveFreq m m')

/-- Spectral multiplier: sign, time frequency index and spatial frequency magnitude `n ≥ 1`. -/
def csp (f : Sense → ℤ → ℕ → ℂ) : COp WaveIx WaveIx :=
  fiberOp fun k => sp fun s => f s k

attribute [irreducible] sp csp

/-! ### TT projection -/

/-- Spatial transverse-traceless projection (includes symmetrization). -/
def sprojectTT : SOp WaveIx WaveIx :=
  jointDegree fun _ m m' => if m + 4 = m' ∨ m' + 4 = m then 1 else 0

def projectTT : COp WaveIx WaveIx :=
  fiberOp fun _ => sprojectTT

def IsTT (x : Wave) : Prop := projectTT x = x

/-! ### Basic multipliers -/

open Classical in
/-- Sharp spectral cutoff. -/
def spectralCut (p : Sense → ℤ → ℕ → Prop) : COp WaveIx WaveIx :=
  csp fun s k n => if p s k n then 1 else 0

def senseCut (s : Sense) : COp WaveIx WaveIx :=
  spectralCut fun s' _ _ => s' = s

/-- Sign involution (+ on positive fields, − on negative fields). -/
def senseOp : COp WaveIx WaveIx :=
  csp fun s _ _ => s.val

/-- Spatial frequency magnitude `h`. -/
def waveOp : COp WaveIx WaveIx :=
  csp fun _ _ n => n

variable [Period]

/-- Sign times temporal frequency. -/
def senseTau : COp WaveIx WaveIx :=
  csp fun s k _ => s.val * tau k

def coneOK (w : ℝ) (s : Sense) (k : ℤ) (n : ℕ) : Prop :=
  |s.val * tau k - n| ≤ w * n

/-- Sharp cone cutoff of relative width `w`. -/
def coneCut (w : ℝ) : COp WaveIx WaveIx := spectralCut (coneOK w)

def InCone (w : ℝ) (x : Wave) : Prop := coneCut w x = x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
