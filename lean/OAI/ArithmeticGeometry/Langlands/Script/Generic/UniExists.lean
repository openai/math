module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Seat
public import OAI.NumberTheory.Langlands.ED.Code.Shift
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Integral

/-!
# Existence of a unisolvent ultrafilter
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands.ED Torsion Code
open scoped Matrix

variable [Division] [TorsionData] [TorsionLaws] [Phases] [UnaryLaws]
variable [Division.Laws] [PhaseLaws]

open Filter

theorem uni_exists (d : Type) [Fintype d] : ∃ l : Ultrafilter (Param d), Uni l := by
  let Z : Filter (Param d) := {
    sets := {s | ∃ (W : Width d), ∃ f ∈ gamma W, f ≠ 0 ∧ ∀ c, f c ≠ 0 → c ∈ s}
    univ_sets := ⟨_, _, gamma_one, one_ne_zero, fun _ _ => trivial⟩
    sets_of_superset := by
      rintro _ _ ⟨_, _, hf, nf, e⟩ h
      exact ⟨_, _, hf, nf, fun c n => h (e c n)⟩
    inter_sets := by
      rintro _ _ ⟨_, _, hf, nf, e⟩ ⟨_, _, hg, ng, a⟩
      refine ⟨_, _, gamma_mul hf hg, gamma_mul_ne hf hg nf ng, ?_⟩
      intro c ne
      obtain ⟨u, v⟩ := mul_ne_zero_iff.mp ne
      exact ⟨e c u, a c v⟩ }
  have : Z.NeBot := by
    refine ⟨fun h => ?_⟩
    have emp : ∅ ∈ Z := by rw [h]; exact mem_bot
    obtain ⟨_, _, _, nf, e⟩ := emp
    obtain ⟨x, hx⟩ := Function.ne_iff.mp nf
    exact e x hx
  refine ⟨Ultrafilter.of Z, fun W _ f hf eq => ?_⟩
  by_contra nf
  have ev : ∀ᶠ c in Z, f c ≠ 0 := ⟨_, _, hf, nf, fun _ => id⟩
  obtain ⟨_, e, n⟩ := (eq.and (ev.filter_mono (Ultrafilter.of_le Z))).exists
  exact n e

end OAI.ArithmeticGeometry.Langlands.Script.Generic
