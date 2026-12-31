module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Supply

/-!
# Cap formula after a full request

Expansion of the bill with one last full request as a supremum of
capped readings, with any stock usage followed by one leg of powers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L : Type}

variable [Process] [Helpers] [Finite L]
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
variable {T : Stamp c.s p N L}

variable {Z : Signal p L} {b : ℝ} {x : Book N}

lemma total_full_cap (hK : K.Good) (hz : K.Open Z) (ht : T.Legal K.osc) :
    total c P (K.add (full c.frame x Z b)) T =
    ⨆ j, ⨆ n, ⨆ w, ⨆ _ : UsesStock K.stock w,
      ⨆ cap, P * c.frame.cap c.reader K.osc noPenalty cap
        ((roll w T).pair ((Offer.step c.frame x Z b (fine j)).powers n)) := by
  rw [total_add_full hK hz ht]
  apply iSup_congr; intro j
  have ha : Proper K.osc (Offer.step c.frame x Z b (fine j)).val :=
    hz.legal_full _ (step_mem_full ..)
  rw [total_add_singleton hK ha ht]
  apply iSup_congr; intro n
  simp only [total,bill, ← Probe.mul_iSup]
  congr 1
  refine iSup_congr fun w => iSup_congr fun hw =>
    Frame.damp_same c.readerLaw _ hK.toValid
      (hw.roll_legal hK.legal ((Offer.legal_powers ha).pair ht)) ?_
  exact (roll_same (.comm ..) w).trans (roll_pair ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
