module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.ProperDescent
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Charted spaces admit proper descent
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set Function Filter _root_.CategoryTheory Space

variable {k : Type} [Field k] [ChartedAPI k] {Y : Space k}

lemma Charted.perfectPresentation (hy : Charted Y) : PerfectPresentation Y := by
  obtain ⟨U, a, ha, ho⟩ := hy.atlas
  obtain ⟨p, _, _, _, -⟩ := ha.domain
  have := ha.domain.qcSepScheme
  have := ha.domain.charted.isPerfect p
  refine ⟨p, ‹_›, inferInstance, Chart U, Chart.A, fun i => i.ι ≫ a,
    fun i => i.perfectRing p, ?_, ?_⟩
  · have et (i : Chart U) : Etale (i.ι ≫ a) := i.openImm.etale.comp ha.etale
    refine FpqcJoint.of_flat_lfp (fun i => (etale_iff.mp (et i)).1)
      (fun i => (etale_iff.mp (et i)).2.2) fun y => ?_
    obtain ⟨x, rfl⟩ := ho y
    obtain ⟨i, hi⟩ := Chart.cover x
    rw [← i.range_ptMap] at hi
    obtain ⟨u, rfl⟩ := hi
    exact ⟨i, u, by simp⟩
  · have hc (i : Chart U) := (ha.domain.openImm i.openImm).charted
    exact fun i j => ((hc i).pb (hc j) hy _ _).reduced

end OAI.NumberTheory.Langlands.AG
