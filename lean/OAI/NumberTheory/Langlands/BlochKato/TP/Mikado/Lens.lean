module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Optic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Level

/-!
# Entropy Zoom is a thin-tower optic
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open Scale

variable {E : Point} {p : ℕ} [Fact p.Prime]

theorem zoom_optic (P : Zoom E) : Optic p P (height p) where
  high := height_tendsto (Fact.out (p := p.Prime)).one_lt
  rate := by
    have hp := (Fact.out (p := p.Prime)).one_lt
    rw [← ENNReal.ofReal_one]
    apply weight_tendsto_of_approx
    simpa [level, Real.log_pow] using approx_log_level hp
  stone {X} h := (Zoom.thick P (Filter.Eventually.of_forall fun _ => h.finite_all _)).stone

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
