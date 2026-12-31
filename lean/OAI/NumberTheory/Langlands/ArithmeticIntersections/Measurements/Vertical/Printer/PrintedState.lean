module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printer.Enter
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printer.Test
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printed

/-!
# Residence by printed atlases
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal OC Filter
open scoped NNRat ENNReal

variable {p : ℕ} [Fact p.Prime] {N L M : Type}

namespace Printer

open Assembly Assembly.Model _root_.MeasureTheory

variable [Engine] [Finite L] [Finite M] [Nontrivial N]
variable {P : UpgradeProgram p M} {a : Apt N} (A : Printer P a)
variable {r : P.R → QpBar p} {t b d : ℝ}
variable {D : Stage p N (.fixed L)} {w : World D} {f : L → M}

lemma printed_final (c : LocalScene p N) (m : ℕ)
    (r : P.R → QpBar p) (t : ℝ) (f : L → M) (e) (b : ℝ) :
    Printed c ((A.place c m r t f e).finalKit b) := by
  let z := A.place c m r t f e
  have h : Printed c z.kit :=
    (((A.atlas.printed c m).shift t).pull f).rename (((A.atlas.valid c m).good.shift t).pull f) e
  exact h.add (.span _ z.live.isOpen _)

lemma resident_state (c : LocalScene p N)
    (t : ℝ) (r : P.R → QpBar p) (b : ℝ) :
    Resident c (A.state c t r b) := by
  intro ε he
  let D : Stage p N (.fixed M) :=
    ⟨.of atTop,id,tendsto_id.mono_left (Ultrafilter.of_le _),fun _ => c,1⟩
  let s := A.stack D D.tail (fun _ => r) t id 1
  have ha : (s.buy b).Allows (fun _ => A.state c t r b) := by
    simpa using (A.allows_state (w := s.buy b)).mpr
      ⟨(s.in_buy b).ledger.holds,A.grade_paid D.tail 1 le_rfl⟩
  have hb : Probe.Approx D.U (s.price b) (fun _ => (A.state c t r b).val) := by
    simpa [s,A.state_val] using A.approxStack (D := D) r b t id 1
  obtain ⟨n,h₁,h₂,h₃⟩ := ((ha ε he).and ((hb.le ε he).and (hb.ge ε he))).exists
  exact ⟨_, -(s.z n).offset,(s.z n).good_final b,A.printed_final _ _ ..,h₂,h₃,h₁⟩

end Printer

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
