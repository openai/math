module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.RootTower
public import OAI.NumberTheory.Langlands.AG.ChowBuild.Closed
public import OAI.NumberTheory.Langlands.AG.FrCompare
public import OAI.NumberTheory.Langlands.AG.PullFlat
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.MorphismsAtlas
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.MorphismsBaseChange
import OAI.NumberTheory.Langlands.AG.FTSepTools
import OAI.NumberTheory.Langlands.AG.MorphismsRed
import OAI.NumberTheory.Langlands.AG.FrobeniusGeometry
import OAI.NumberTheory.Langlands.AG.PerfectEquiv.RootEquiv
import OAI.NumberTheory.Langlands.AG.Cocycle
import OAI.NumberTheory.Langlands.AG.Exact
import OAI.NumberTheory.Langlands.AG.Projective
import OAI.NumberTheory.Langlands.AG.QcqsMap

/-!
# Ordinary geometric inputs
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

lemma sober (k : Type) [Field k] : SoberAPI k where
  sober := pt_quasiSober

lemma efface (k : Type) [Field k] : QC.RootEfface k where
  exists_u p _ _ _ X Y _ _ f := by
    obtain ⟨U,u,a,_,s⟩ := affine_flat_atlas X
    have := a.qcSepScheme
    have := s.pull_faithful
    exact ⟨U,inferInstance,u,(a.baseChange _).qcSepScheme,a.affine_to _,a.affine_to _,
      (QC.pullPushAdj u).unit_mono_of_L_faithful⟩

private lemma finiteRoot (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (X : Space k) [FTSep X] : FiniteMap (X.rootProjHom p) :=
  finiteMap_rootProjHom p (FTSep.finiteType _).locallyFiniteType

variable (k) [AmpleAPI]

lemma rootGeoAPI : RootGeoAPI k where
  fts p _ _ _ X _ := (finiteRoot p X).proper.ftSep
  qp p _ _ _ X _ := (finiteRoot p X).projMap.quasiProjMap.qp_of_target
  affine p _ _ _ X _ := (finiteRoot p X).affine
  proper p _ _ _ X _ := (finiteRoot p X).proper

lemma redAPI : RedAPI k where
  closed := closedImm_red
  qp hs := (closedImm_red hs).finiteMap.projMap.quasiProjMap.qp_of_target

lemma ordinaryAPI : OrdinaryAPI k where
  pt := (ProjMap.of_isIso (𝟙 (pt k))).qp
  qcqs _ _ := inferInstance
  pullback s := QP.pullback s (QcSepScheme.sep _)
  lfp {X Y} _ _ f := by
    apply Locally.of_chart
    intro A B x y hx hy φ e
    have : IsNoetherianRing A := QC.noethCharts_of_ftSep Y y hy
    exact RingHom.FinitePresentation.of_finiteType.mp
      ((FiniteType.of_ftSep f).locallyFiniteType.chart hx hy e)
  proper {X Y} _ _ {f} h := {
    finiteType := .of_ftSep f
    separated := separated f
    universallyClosed := h
  }
  root_pe := PerfectEquiv.root_proj

end ChowBuild
end OAI.NumberTheory.Langlands.AG
