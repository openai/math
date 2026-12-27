module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya.Boxes

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube

open Kakeya Set MeasureTheory

theorem kakeya_lower :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (ι : Type) [Fintype ι] (t : ι → ℝ) (ε : ℝ),
      0 ≤ t → t ≤ 1 → 0 < ε → ε < 1/2 →
      ∃ n : ℕ, Real.log (1+n) ≤ ((Fintype.card ι + 1 : ℝ) / ε)^C ∧
        ∃ g, Ridge n g ∧ wrong (lower t) g ≤ ε := by
  obtain ⟨C,hC,h⟩ := boxes
  refine ⟨C,hC,?_⟩
  intro ι _ t ε ht hu he he'
  cases isEmpty_or_nonempty ι
  · let q : Score ι := AffineMap.const ℝ _ 1
    have ne : q ≠ 0 := by
      intro eq
      have : q 0 = 1 := rfl
      rw [eq] at this
      exact zero_ne_one this
    refine ⟨1,?_,_,Ridge.one q ne,?_⟩
    · apply le_trans (b := 1)
      · exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by norm_num)
      · exact one_le_pow₀ ((le_div_iff₀ he).mpr (by linarith))
    · have e : lower t = bit {x | 0 ≤ q x} := by
        funext x
        apply bit_congr
        exact iff_of_true (fun i => isEmptyElim i) (show (0:ℝ) ≤ 1 from zero_le_one)
      rw [e]
      simpa [wrong] using he.le
  · let Q : Box ι := fun i => ⟨0,t i,le_rfl,ht i,hu i⟩
    obtain ⟨n,g,hg,hn,u⟩ := h ι Q ε he he'
    refine ⟨n, hn.trans (by gcongr; linarith), g, hg.ridge, ?_⟩
    apply le_trans _ u
    unfold wrong
    apply le_of_eq
    apply measureReal_congr
    filter_upwards [full_ae] with x hx
    suffices lower t x = bit (region Q) x by
      change (lower t x ≠ _) = _
      rw [this]
    apply bit_congr
    rw [region_iff]
    exact ⟨fun hlt i => ⟨(inside hx i).1,hlt i⟩,fun hit i => (hit i).2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube
