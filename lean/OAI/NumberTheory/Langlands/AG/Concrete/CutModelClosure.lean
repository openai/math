module

public import OAI.NumberTheory.Langlands.AG.ECy.Cut.CutModel
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
import OAI.NumberTheory.Langlands.AG.Concrete.VouchClosure
import OAI.NumberTheory.Langlands.AG.AffineLimitClosure
import OAI.NumberTheory.Langlands.AG.InvSystem.MorePB
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure

/-!
# Étale-cycle cut: ordinary model rule, closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Concrete

open _root_.CategoryTheory Space QC ECy.Cut

attribute [local instance] ChowField.prime ChowField.perfect

variable (k : Type) [Field k] [ChowField k]

/-- Glossary: cutting étale cycles as calculated on ordinary models. -/
theorem cut_model : Correct k (ringChar k) := by
  apply correct
  · intro U _ L line s
    obtain ⟨a, b, -⟩ := (anchorVouched k).1.cutting ⟨L, line⟩ s 0
    exact ⟨a, b⟩
  intro U hu L line s
  let p := ringChar k
  have := (anchorReads k).2.1
  obtain ⟨X, _, ⟨e⟩⟩ := hu.exists_model p
  obtain ⟨t⟩ := ChowBuild.TowerAPI.perf X
  have h := t.limit.recone e
  -- As in Clear.tower, descend line then section.
  obtain ⟨i, M, hm, ⟨iso⟩⟩ := h.law.lift_bundle_rank line
  obtain ⟨j, hij, b, hb⟩ := h.law.lift_sec (s.map iso.inv)
  have := t.qp j
  refine ⟨⟨_, t.qp j, inferInstance, _, (PerfectEquiv.of_isIso _ e.hom).comp (t.pe j),
    _, hm.pull (t.sys.map hij), b, pullEq (h.comm hij) M ≪≫ iso, ?_⟩⟩
  erw [Iso.trans_hom, Sec.map_comp, ← b.res_eq, hb, ← Sec.map_comp,
    iso.inv_hom_id, Sec.map_id]

end OAI.NumberTheory.Langlands.AG.Concrete

