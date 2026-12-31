module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Contact

/-!
# Width hypothesis for the Kummer argument
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


structure Firing where
  high : Angle → Paint K → Prop
  hot {a : Angle} {d : Paint K} : high a d → B.Hot a d
  sub {a : Angle} {d : Paint K} : high a d → ∀ e, high a (d - a.cut e)

def Linear : Prop :=
  ∀ (a : Angle) {e : Seam K} (_ : Fray e) {d} (_ : B.Hot a d),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u {t}, 0 ≤ t →
      B.E.length (B.H a e 1 t (d + B.tick a.x u)) ≤ ENNReal.ofReal (C*t)

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
