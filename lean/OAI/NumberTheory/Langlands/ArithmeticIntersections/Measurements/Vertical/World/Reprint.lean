module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Clean
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReflect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldSteps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldDiagonal

/-!
# Reaching a reading with finite-specification transactions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal OC Filter
open scoped NNRat ENNReal

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} {M : Type}

namespace World
variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v w : World D} {a b d t : ℝ} {S R : D.Basket}
variable {x : Book N} {Y Z : Raw p Ls} {q : ℚ≥0}

variable [Process] [Helpers]

/-- If we could buy the reading in general, we can also buy it preserving
finite specification (assuming the signal is in an open-label chart). -/
lemma reprint (h : w.Cost v a) (ho : w.Open Z) (hv : v.Read x Z b) :
    ∃ u, w.Cost u a ∧ w.Prints u ∧ u.Read x Z b := by
  obtain ⟨f,-,hf,ht⟩ := exists_seq_strictMono_tendsto b
  have aux (i) : ∃ u, w.Cost u a ∧ w.Prints u ∧ u.Read x Z (f i) := by
    obtain ⟨m,k,hm⟩ := ((afford_varStep_slow (.of_forall fun _ =>
      h.afford ho.legal_step (hv _ (hf i) _))).and tendsto_slow).exists
    refine ⟨_,k.add,prints_add ?_,((has_add k.legal).varStep_firm (ho.extend k.add.le) hm).read⟩
    exact ho.mono fun _ e => .step _ e _ _
  choose u hc hp hr using aux
  obtain ⟨g,hc,hp,hr⟩ := ((diag_cost (.of_forall hc)).and ((diag_prints hp).and
    (diag_read_of_lt fun d hd => (ht.eventually_const_le hd).mono fun i hi => (hr i).mono hi))).exists
  rw [diag_const] at hc
  exact ⟨_,hc,hp,hr⟩


end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
