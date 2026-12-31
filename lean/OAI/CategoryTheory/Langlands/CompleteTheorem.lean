module

public import OAI.NumberTheory.Langlands.CutsRealization
public import OAI.NumberTheory.Langlands.ExReg
import OAI.NumberTheory.Langlands.Covers.CompleteCore
import OAI.NumberTheory.Langlands.ModelA.FreeModel
import OAI.NumberTheory.Langlands.AbelSbBasic

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

theorem proveExRegAPI [Covers.Realization.{0}] [HasRealizations.{0}] : ExRegAPI where
  exists_completion := by
    intro C S h
    obtain ⟨M, hm⟩ := S.exists_model
    obtain ⟨D, _, i, ⟨R⟩⟩ := M.freePP.exists_realization
    have hg : i.Generates := by
      refine ⟨R.dense, ?_⟩
      intro X q
      obtain ⟨p, rfl⟩ := R.cut_surjective q
      obtain ⟨Y, Z, f, g, rfl⟩ := M.freePP_free p
      exact ⟨_, _, f, g, by simp [AF.preRange, RawPP.ppair]⟩
    have hr : S.RealizesK i := by
      intro X Y Z f g
      have hc : (i.map f).ker ≤ (i.map g).range ↔ M.freePP.pre f ⊥ ≤ M.freePP.map g ⊤ := by
        rw [← (R.cutIso X).le_iff_le]
        simp
      rw [hc, M.freeModel.le_iff]
      simp only [M.freeModel.mem_pre, M.freeModel.mem_bot, M.freeModel.mem_map,
        M.freeModel.mem_top, true_and]
      simpa [M.act_aid] using! hm f (aid X) g
    exact ⟨D, _, i, Covers.resolves h hr hg, fun f => Covers.epi_iff hr f⟩

end OAI.CategoryTheory.Langlands
