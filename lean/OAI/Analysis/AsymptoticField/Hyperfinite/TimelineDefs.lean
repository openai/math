module

public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions

/-!
# Hyperfinite timelines

A hyperfinite list of strictly increasing breakpoints in `𝓡`, for
gluing traversals with prescribed durations. Here and below,
"hyperfinite" assumes joint near-internality of the family, and
indices run over an initial segment of `Hyper ℕ`.

This file contains just the data definitions. For the theory see
`OAI.Analysis.AsymptoticField.Hyperfinite.Timeline`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Hyperfinite

open Set

variable [Scale]

/-- A positive number of consecutive segments of positive length. -/
structure Timeline where
  n : Hyper ℕ
  t : Hyper ℕ → 𝓡
  pos : 0 < n
  ni : NearlyInternalOn t (Iic n)
  step : ∀ i, i < n → t i < t (i + 1)

namespace Timeline

variable (T : Timeline)

def start := T.t 0
def stop := T.t T.n
def span := Icc T.start T.stop
def seg (i : Hyper ℕ) := Icc (T.t i) (T.t (i + 1))
def dur (i : Hyper ℕ) := T.t (i + 1) - T.t i

/-- Position on segment, from normalized time in [0,1]. -/
def stamp (i : Hyper ℕ) (u : 𝓡) := T.t i + T.dur i * u

/-- Inverse to stamp. -/
def phase (i : Hyper ℕ) (x : 𝓡) := (x - T.t i) / T.dur i

/-- Row `i` of the timeline: segment extended left (respectively
right) if first (respectively last). -/
def row (i : Hyper ℕ) : Set 𝓡 :=
  {x | (0 < i → T.t i ≤ x) ∧ (i + 1 < T.n → x ≤ T.t (i + 1))}

/-- Locate row containing time. At seams we allow arbitrary
tie-breaking. We will use exact agreement on overlaps; `idx` itself is
not assumed nearly internal. -/
def idx (x : 𝓡) : Hyper ℕ :=
  Classical.epsilon fun i => i < T.n ∧ x ∈ T.row i

/-- Piecewise definition, indexed by row. The time argument of each
piece is absolute, not measured from the start of the row. -/
def glue {Y : Type*} (f : Hyper ℕ → 𝓡 → Y) (x : 𝓡) : Y :=
  f (T.idx x) x

/-- A time scale fitting under all the segment durations. Used for
matching pieces on collars of ultrametric radius `r`. -/
structure Fits (r : ℝ) : Prop where
  pos : 0 < r
  le : ∀ i, i < T.n → r ≤ ‖T.dur i‖

end Timeline

end Hyperfinite

end

end OAI.Analysis.AsymptoticField
