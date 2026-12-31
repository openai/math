module

public import OAI.NumberTheory.Langlands.AG.ProjSpace.Chart
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Nonvanishing

import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Projective charts form an open cover -/

public section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space QC

lemma Space.onSet_injective {k : Type} [CommRing k] (X : Space k) :
    Function.Injective X.onSet :=
  Function.LeftInverse.injective
    (show Function.LeftInverse (fun S : Subsp X => Set.range (ptMap S.ι)) X.onSet
      from range_ptMap_onSet)

namespace ProjSpace

variable {k : Type} [CommRing k] (X : Space k) {ι : Type}
variable {A : CommAlgCat.{0} k}

lemma range_chart (i : ι) : Subsp.range (chart X i) = (coord X i).away := by
  ext A y
  rw [Sec.away_mem_line]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨Chart.frame x, (Chart.frame x).coeff_injective ?_⟩
    rw [Chart.coeff_frame_self, Line.Frame.coeff_vec]
  · rintro ⟨e,h⟩
    exact ⟨_,chart_app_of_frame e (by rw [← h,Line.Frame.coeff_vec])⟩

lemma openImm_chart (i : ι) : OpenImm (chart X i) :=
  OpenImm.of_open _ ((coord X i).isOpen_nonvanishing (O1 X ι).isLine.isBundle)
    fun y => show (Subsp.range (chart X i)).mem y ↔ (coord X i).away.mem y by
      rw [range_chart]

lemma range_ptMap_chart (i : ι) :
    Set.range (ptMap (chart X i)) = (coord X i).nonvanishing :=
  Space.onSet_injective _ ((openImm_chart X i).range.symm.trans (range_chart ..))

lemma cover_chart (p : (ProjSpace X ι).Pt) :
    ∃ i, p ∈ Set.range (ptMap (chart X i)) := by
  simp_rw [range_ptMap_chart]
  exact Generates.exists_nonvanishing (fun _ => span_coord) p

end ProjSpace
end OAI.NumberTheory.Langlands.AG
