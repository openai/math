module

public import OAI.NumberTheory.Langlands.AG.Smooth

public import OAI.NumberTheory.Langlands.AG.ChowBuild.Tower
public import OAI.NumberTheory.Langlands.AG.ChowBuild.RootTower
public import OAI.NumberTheory.Langlands.AG.MorphismsBaseChange
public import OAI.NumberTheory.Langlands.AG.DimensionBasic
public import OAI.NumberTheory.Langlands.AG.PerfectEquiv.RootEquiv
public import OAI.NumberTheory.Langlands.AG.ChowModel

/-!
# Tower of twisted models
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space
variable {k : Type} [Field k] [ChowField k]
variable {X : Space k}

lemma Tower.good [AffineLimitLaw] [BM (Space k)] [ChowModelAPI k] (r : Tower X) :
    Good X := by
  have := r.limit.law.qcqs
  obtain ⟨n⟩ := r.ne
  exact (r.pe n).good_iff.mpr inferInstance

local notation "p" => ringChar k

lemma smooth_stage (h : Smooth (toPt X)) (n) :
    Smooth (toPt (X.rootStage p n)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.baseChange (rootTwist p)

def Tower.transport {Y : Space k} (r : Tower X) (f : Y ⟶ X) [IsIso f] : Tower Y where
  Idx := r.Idx
  sys := r.sys
  proj i := f ≫ r.proj i
  limit := {
    comm e := by rw [Category.assoc,r.limit.comm]
    lift x h := by
      obtain ⟨y,hy⟩ := r.limit.lift x h
      refine ⟨(inv f).app y,fun i => ?_⟩
      rw [← comp_app,IsIso.inv_hom_id_assoc,hy]
    uniq x y h := by
      have e : f.app x = f.app y := r.limit.uniq _ _ h
      simpa only [← comp_app,IsIso.hom_inv_id,id_app] using congrArg ((inv f).app) e
    stage := r.limit.stage
    transition := r.limit.transition }
  qp := r.qp
  pe i := (PerfectEquiv.of_isIso _ f).comp (r.pe i)

variable [OrdinaryAPI k]

lemma pure_stage {d} (h : PureDim X d) (n) :
    PureDim (X.rootStage p n) d :=
  h.of_homeo ((RT.rootMap_pe X (Nat.zero_le n)).isHomeomorph.homeomorph _).symm

variable [RootGeoAPI k]

def twist (X : Space k) [QP X] : Tower (X.perfection p) where
  Idx := ℕ
  sys := X.rootSystem p
  proj := perfection.π _ _
  limit := RT.limit X
  qp := RT.stage X
  pe := PerfectEquiv.root_proj_n _ X

end ChowBuild
end OAI.NumberTheory.Langlands.AG
