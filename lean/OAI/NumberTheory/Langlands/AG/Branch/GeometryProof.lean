module

public import OAI.NumberTheory.Langlands.AG.BranchGeometry
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.RangeAPI
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.Extra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.AG.Branch.Thicken.DoThicken
import OAI.NumberTheory.Langlands.AG.Branch.Criterion
import OAI.NumberTheory.Langlands.AG.MoreEmbedding
import OAI.NumberTheory.Langlands.AG.GrassProperties
import OAI.NumberTheory.Langlands.AG.AffineChart
import OAI.NumberTheory.Langlands.AG.ColoringBundle
import OAI.NumberTheory.Langlands.AG.EtaleAtlas

/-!
# Geometry API from ample and charted geometry
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Branch

open _root_.CategoryTheory Space


theorem geometryAPI (k : Type) [Field k] [IsAlgClosed k]
    [ChartedAPI k] [ChartedExtra k] [AmpleAPI] [RangeAPI k] :
    BranchGeometryAPI k where
  criterion hx hy hc hd := by
    -- as in AmpleClosure
    have : ProperProj k := {
      proper := fun _ _ _ =>
        Grass.Build.proper (by intro A x; rw [QC.free_obj]; infer_instance) 1
      coord := fun X _ _ i => ProjSpace.affine_coord X i }
    have : ProjFacts k := ProperProj.facts
    have hy' := hy
    obtain ⟨p,_,_,_,-⟩ := hy'
    exact Criterion.byRange p hx hy hc hd
  thickening := Thicken.thickening
  charted {Z E X f i p} h hx := by
    obtain ⟨j,t,-⟩ := palette.exists_classifier h.branch
    obtain ⟨e,r,-⟩ := h.iso t
    obtain ⟨hc,hm⟩ := RangeAPI.palette h.branch hx Unit
    have he := Charted.of_iso e hc
    obtain ⟨U,u,hu,su⟩ := he.atlas
    have := hu.domain.qcSepScheme
    obtain ⟨B,v,hv,sv⟩ := exists_affine_etale (X := U) isCompact_univ
    have hvu : PQPChart (v ≫ u) :=
      ⟨hu.domain.etale_affine hv (.spec _),ChartedAPI.etale_comp hv hu.etale⟩
    refine ⟨he,B,v ≫ u,hvu.domain,hvu.etale,?_,?_⟩
    · intro x
      obtain ⟨y,rfl⟩ := su x
      obtain ⟨z,rfl⟩ := sv (Set.mem_univ y)
      exact ⟨z,ptMap_comp ..⟩
    · rw [← r, ← Category.assoc]
      exact (hm (hvu.comp (ChartedAPI.etale_isIso _))).etale

end OAI.NumberTheory.Langlands.AG.Branch
