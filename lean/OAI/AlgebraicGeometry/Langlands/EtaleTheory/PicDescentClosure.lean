module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.PicDescent

import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm.GmZero
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm.SlotInjective
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm.SlotSurjective
import OAI.NumberTheory.Langlands.AG.BundleDesc
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-! # Comparing the Picard group and unit cocycles -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands

open _root_.CategoryTheory AG QC

public theorem picDescent : PicDescent where
  bijective {S _ X} h := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro l
      induction l with
      | cls L =>
        obtain ⟨P,hP,⟨E⟩,-⟩ := h L L
        rw [h.calc_c hP E, Gm.correct.cls_zero_iff]
        exact E.cls_zero (Gm.joint hP)
    · intro x
      obtain ⟨P,hP,z,rfl⟩ := Gm.represent x
      have hj := Gm.joint hP
      obtain ⟨L,E,rfl⟩ := Gm.exists_frames z hj fun _ e =>
        hj.hasRank fun j A y =>
          (HasRank.self A).equiv (appEquiv (e j) y).symm
      exact ⟨_, h.calc_c hP E⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
