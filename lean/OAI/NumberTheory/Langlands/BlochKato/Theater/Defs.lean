module

public import OAI.NumberTheory.Langlands.BlochKato.Mirror
public import OAI.NumberTheory.Langlands.BlochKato.Engine.Fine
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Calibrated
public import OAI.NumberTheory.Langlands.Reel.Surface
public import OAI.NumberTheory.Langlands.Reel.Grid
public import OAI.NumberTheory.Langlands.Reel.Quality

/-!
# Movie theaters

Calibrated engines over all widths of one reel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

abbrev Theater (C : Reel K) (S : Roll K) :=
  ∀ k, Engine (C.surface S k)

/-- Engine and calibration capabilities for the square energy arguments. -/
structure Theater.Good {C : Reel K} {S : Roll K} (R : Theater C S) (D : Hub)
    (r : ℝ) : Prop where
  quality : C.Quality D.ℓ
  budget : C.Budget S
  pos : 0 < r
  rate {k} : 0 < k → (R k).X.rate (Lab.ofFinite (D.W k)) = r
  fine (k) : (R k).Fine
  flip (k) : (R k).flip.Fine
  acquire {P : Cal.Pattern C D} {d} : P.Valid d → Cal.Acquired P r R

end OAI.NumberTheory.Langlands.BlochKato
