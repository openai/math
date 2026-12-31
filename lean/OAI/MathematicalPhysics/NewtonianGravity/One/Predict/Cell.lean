module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# One-dimensional threshold guards

For piecewise constant data in the dither parameter.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Predict

def cell (cuts : Finset ℝ) (ζ : ℝ) : ℕ := (cuts.filter (· ≤ ζ)).card

def Clear (cuts : Finset ℝ) (ζ r : ℝ) : Prop := ∀ u ∈ cuts, r ≤ |ζ - u|

variable {cuts : Finset ℝ} {ζ ζ' r : ℝ}

lemma cell_le (cuts : Finset ℝ) (ζ : ℝ) : cell cuts ζ ≤ cuts.card :=
  Finset.card_filter_le ..

@[simp] lemma cell_empty (ζ : ℝ) : cell ∅ ζ = 0 := rfl

private lemma cell_subset (h : ζ ≤ ζ') : cuts.filter (· ≤ ζ) ⊆ cuts.filter (· ≤ ζ') := by
  intro i hi
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h1, h2.trans h⟩

lemma monotone_cell (cuts : Finset ℝ) : Monotone (cell cuts) :=
  fun _ _ h => Finset.card_le_card (cell_subset h)

lemma measurable_cell (cuts : Finset ℝ) : Measurable (cell cuts) :=
  (monotone_cell cuts).measurable

lemma cell_eq_iff :
    cell cuts ζ = cell cuts ζ' ↔ ∀ u ∈ cuts, u ≤ ζ ↔ u ≤ ζ' := by
  refine ⟨fun e u hu => ?_, fun h => congrArg Finset.card (Finset.filter_congr h)⟩
  have eq : cuts.filter (· ≤ ζ) = cuts.filter (· ≤ ζ') := by
    rcases le_total ζ ζ' with h | h
    · exact Finset.eq_of_subset_of_card_le (cell_subset h) e.ge
    · exact (Finset.eq_of_subset_of_card_le (cell_subset h) e.le).symm
  have : u ∈ cuts.filter (· ≤ ζ) ↔ u ∈ cuts.filter (· ≤ ζ') := eq ▸ Iff.rfl
  simpa only [Finset.mem_filter, hu, true_and] using this

lemma Clear.cell_eq (h : Clear cuts ζ r) (small : |ζ - ζ'| < r) :
    cell cuts ζ = cell cuts ζ' := by
  refine cell_eq_iff.mpr fun u hu => ?_
  have lt := small.trans_le (h u hu)
  constructor
  · intro h
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at lt
    exact ((sub_lt_sub_iff_left _).mp ((le_abs_self _).trans_lt lt)).le
  · contrapose!
    intro h
    rw [abs_sub_comm, abs_sub_comm ζ u, abs_of_nonneg (sub_nonneg.mpr h.le)] at lt
    exact (sub_lt_sub_iff_right _).mp ((le_abs_self _).trans_lt lt)

lemma Clear.mono (h : Clear cuts ζ r) {r' : ℝ} (le : r' ≤ r) : Clear cuts ζ r' :=
  fun u hu => le.trans (h u hu)

lemma Clear.move (h : Clear cuts ζ r) {r' : ℝ} (le : |ζ - ζ'| + r' ≤ r) :
    Clear cuts ζ' r' :=
  fun u hu => le_of_add_le_add_left ((le.trans (h u hu)).trans (abs_sub_le ..))

lemma isClosed_clear (cuts : Finset ℝ) (r : ℝ) : IsClosed {ζ | Clear cuts ζ r} := by
  simp only [Clear, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_id.sub continuous_const).abs

end OAI.MathematicalPhysics.NewtonianGravity.One.Predict
