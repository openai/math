module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSplit
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafStep
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocalization

/-! # Points over probes split -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site

open CategoryTheory NumberTheory.Langlands.AG Space

variable {S : Site} [S.Spatial]

lemma split_probe (a : S.Probe) (p : S.Pt (S.space a)) : p.Split := by
  obtain ⟨F, h⟩ := Geo.field a
  revert p
  rw [h]
  intro p N
  obtain ⟨K, e⟩ := Geo.field p.probe
  suffices ∀ (x : S.space p.probe ⟶ spec F) (N : S.Nhd x),
      ∃ s, x ≫ s = N.t ∧ s ≫ N.u = 𝟙 _ from this p.x N
  rw [e]
  intro x
  obtain ⟨z, rfl⟩ := spec.sp_surjective x
  have := StrictLocal.field F
  exact fun N => StrictLocal.split z (Spatial.et N.chart) N.t N.w

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Site

lemma Sh.step_bijective {S : Site} [S.Spatial] {X : Spc} (F : Sh S X)
    {p q : S.Pt X} (a : Pt.Step p q) :
    Function.Bijective (F.step a) := by
  induction a using Pt.Step.induction with
  | h t =>
    exact ((F.pull p.x).split_eval _ (split_probe _ t)).comp (F.evalEquiv p).symm.bijective

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
