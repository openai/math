module

public import OAI.NumberTheory.Langlands.EaselPlan

/-!
Common band.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Easel

variable {I : Type} {cut : I → Cell Plane}

lemma envelope [Finite I] {σ : ℝ} (hs : σ = 1 ∨ σ = -1)
    (hc : ∀ i, ∃ l u : ℝ, 0 < l ∧ l < u ∧ ∀ q ∈ cut i, σ*q.im ∈ Set.Ioo l u) :
    Nonempty (Design cut) := by
  classical
  choose l u hl hlt hu using hc
  let := Fintype.ofFinite I
  let L := insert (1:ℝ) (Finset.univ.image l)
  let U := insert (2:ℝ) (Finset.univ.image u)
  have hL : 1 ∈ L := Finset.mem_insert_self ..
  have hU : 2 ∈ U := Finset.mem_insert_self ..
  refine design ⟨decide (σ = 1), L.min' ⟨_,hL⟩, U.max' ⟨_,hU⟩, ?_, ?_, ?_, ?_⟩
  · rcases Finset.mem_insert.mp (L.min'_mem ⟨_,hL⟩) with he | he
    · rw [he]; norm_num
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    rw [← hi]
    exact hl _
  · exact (L.min'_le _ hL).trans_lt ((show (1:ℝ)<2 by norm_num).trans_le (U.le_max' _ hU))
  · intro i q hq
    refine (L.min'_le (l i) (by simp [L])).trans_lt ?_
    rcases hs with rfl|rfl <;> norm_num <;> simpa using (hu i q hq).1
  · intro i q hq
    refine lt_of_lt_of_le ?_ (U.le_max' (u i) (by simp [U]))
    rw [abs_lt]
    rcases hs with rfl|rfl <;> constructor <;>
      linarith [(hu i q hq).1,(hu i q hq).2,hl i,hlt i]

end Easel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
