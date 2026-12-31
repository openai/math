module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Extraction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.ProcessClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Closure

/-!
# Literal page price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue

open Oscillator Literal OC

variable {p : ℕ} [Fact p.Prime] {N L : Type}

/-- Discharge class premises of catalogue results. -/
theorem ground : Process ∧ Helpers :=
  ⟨@Oscillator.process helpers dagTheorem, helpers⟩

variable [Finite L]
variable {c : LocalScene p N} {T : Stamp c.s p N L}

/-- Price formula for literal polynomial data. -/
theorem Page.price (point : Bool) {P : Page c.s p N L}
    (h : P.Good) (ht : T.Legal P.osc) (B : Probe c.D.data L) :
    (∀ (m : Menus point P.wants) (w : Caps),
      let A := P.filled c.frame m T
      Valid c.budget (c.frame.src P.osc noPenalty w A)
        (c.frame.dst P.osc noPenalty w A) A.tag (c.frame.entries P.osc w A)) ∧
    (total c B (P.kit c.frame) T).price =
      ⨆ m : Menus point P.wants, ⨆ w : Caps,
        (B * c.frame.cap c.reader P.osc noPenalty w (P.filled c.frame m T)).price := by
  let := ground.1
  let := ground.2
  constructor
  · exact fun m w => Process.valid _ _ _ h.valid.toValid (h.filled _ m ht)
  · rw [total, Page.extraction point h ht]
    simp only [Frame.quote, Frame.damp, Probe.mul_iSup, Probe.price_iSup]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue
