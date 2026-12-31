module

public import OAI.Analysis.AsymptoticField.Vector
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Exponents


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField

/-- Coordinate extracting `∂z^k ∂x^p` of velocity component i.
For the z component only p=0 is used. -/
@[ext] structure ObsKey (d : ℕ) where
  i : Fin 3
  p : ℕ
  k : ℕ
  le : p + k ≤ d
  axial : i = 2 → p = 0
deriving DecidableEq

namespace ObsKey
variable {d : ℕ}

/-- Horizontal order of differentiation on the potential. On axis, only
potential modes of (absolute angular) degree at most this can contribute. -/
def mode (l : ObsKey d) : ℕ := if l.i = 2 then 0 else l.p + 1

theorem mode_le (l : ObsKey d) : l.mode ≤ d + 1 := by
  have := l.le
  unfold mode
  split <;> omega

instance : Fintype (ObsKey d) := Fintype.ofInjective
  (fun l => ((l.i, ⟨l.p, by have := l.le; omega⟩, ⟨l.k, by have := l.le; omega⟩) :
    Fin 3 × Fin (d + 1) × Fin (d + 1)))
  (by intro a b h; simpa [ObsKey.ext_iff] using h)

def word (l : ObsKey d) : List (Fin 3) := List.replicate l.k 2 ++ List.replicate l.p 0

theorem length_word_le (l : ObsKey d) : l.word.length ≤ d := by
  simpa [word, add_comm] using l.le

end ObsKey

variable [Scale]

/-- Coordinates for a prescribed jet. -/
abbrev Command (d : ℕ) := ObsKey d → 𝓡

/-- Read the jet coordinates at a point. Complex observations allowed. -/
def observe (d : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (u : AsymptoticVector3 → Fin 3 → E) (x : AsymptoticVector3) (l : ObsKey d) : E :=
  cds Set.univ (l.word.map asymptoticUnitVec) u x l.i

/-- Index for a line in the interpolation list: angular mode, frequency index. -/
abbrev Probe (d : ℕ) := Fin (d + 2) × Fin (d + 1)

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
