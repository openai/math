module

public import OAI.NumberTheory.Langlands.RankHomScore
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.ERealIntegral

/-! Passing costs by mapping. -/

public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory

namespace Degree

variable {L : Type*} [CompleteLattice L] [Ranked L]
  {D : Degree L} {F : Score L}

theorem ae_level_of_ne_bot (h : D.lovasz F ≠ ⊥) :
    ∀ᵐ t ∂volume, D (F.ge t) ≠ ⊥ := by
  have low : LowerIntegrable (D.layer F) volume := by
    refine ⟨(D.measurable_layer F).aemeasurable, lt_top_iff_ne_top.mpr fun e => h ?_⟩
    rw [lovasz, eIntegral, e]
    simp
  filter_upwards [low.ae_ne_bot] with t ht
  intro e
  exact ht (by simp [layer,e])

end Degree

namespace RankHom

variable {L M : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {D : Degree L} {E : Degree M}

theorem lovasz_mapScore (f : RankHom L M) (h : ∀ x, E (f x) = D x) (F : Score L) :
    E.lovasz (f.mapScore F) = D.lovasz F := by
  unfold Degree.lovasz
  congr 1
  funext t
  rw [Degree.layer, Degree.layer, ge_mapScore, h, ← h ⊤, map_top]

end RankHom
end OAI.NumberTheory.Langlands
