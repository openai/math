module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Written
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rubbing

/-!
# Etches with small descriptions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Written

open Measurements Digit Epoch

variable [VerticalSystem] [TestAPI]
variable {p : ℕ} [Fact p.Prime]
variable {D : Type} [AddCommGroup D] [Finite D] [PPower p D]

omit [PPower p D] in
lemma sketch (g : ℕ → DigitPacket p D) (h : ∀ s, (g s).Valid) :
    Written p fun a => a.r.sketch g := by
  intro s
  unfold Epoch.sketch LocalScene.packet
  refine (Ink.heat (g s).base).sup ?_
  exact Ink.join fun r => Ink.join fun hr =>
    Ink.test (fun _ => r.reading) (fun _ => r.valid_reading) ((h s).isDepth r hr)

lemma rub [RowAPI] [PeriodAPI] (t : ℝ) {U : DShell p D} (h : Stony U) :
    Written p fun a => a.r.rub t U :=
  sketch _ ((h.seq_rubbed t).toRubbing.plate t).valid

end Written
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
