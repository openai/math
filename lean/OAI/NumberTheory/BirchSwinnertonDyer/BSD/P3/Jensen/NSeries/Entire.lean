module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Recurrence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.NSeries.NSeries

/-!
# Nuclear entire series give nuclear columns
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory


namespace BSD.P3.Jensen

open TopologicalSpace Vol ArcCat
variable {S : Probe} [S.Saturated]
  {X Y : Entire (Ban ℂ S)} {f : X ⟶ Y}

theorem NSeries.recurrence (hf : NSeries f) : Recurrence f.series := by
  let v (j : Unit × ℕ) := -(2 * Real.log (j.2 + 1))
  obtain ⟨p,hp⟩ := soft_profile_sum (v := v)
    (((hf.soft_coeffs 3).reindex (fun j : Unit × ℕ => j.2)).of_le
      (fun j => by
        dsimp only [v]
        linarith [Real.log_le_sub_one_of_pos (show 0 < (j.2:ℝ)+1 by positivity)])) 1
  refine ⟨p,fun t ht => ?_⟩
  simpa [v,sub_eq_add_neg,add_comm] using hp () t ht

theorem NSeries.nColumn (hf : NSeries f) (U : Opens ℂ) :
    NColumn ((ofEntire U).map f) := by
  refine nColumn_of _ (fun D h => ?_) (column_ofEntire U f).fits.agrees
  rw [expands_ofEntire]
  exact (hf.center _ _).recurrence.exists_col

end BSD.P3.Jensen

end OAI.NumberTheory.BirchSwinnertonDyer
