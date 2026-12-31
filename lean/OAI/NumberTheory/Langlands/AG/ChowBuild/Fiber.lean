module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.RSmooth
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.WP.Geometry
public import OAI.NumberTheory.Langlands.AG.WP.Chow
public import OAI.NumberTheory.Langlands.AG.AffineLimitAPI

import OAI.NumberTheory.Langlands.AG.Projective
import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.WP.Pullback
import OAI.NumberTheory.Langlands.AG.WP.Arrow.ArrowIso
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Flat and proper laws for Grassmannians, weighted projective bundles
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z : Space k}

section
variable [ChowField k] [AffineSpreadLaw] [AmpleAPI] [PerfectAmpleAPI]
  [TargetLocal (k := k) Affine] [TowerAPI k]

lemma proj_bproper [BM (Space k)] [ChowModelAPI k]
    {f : Y ⟶ X} (h : ProjMap f) (hp : LocallyFinitePresentation f) : BProper f :=
  h.proper.universallyClosed.bproper <| qp_rep h.quasiProjMap hp

variable [ChowBM k] [BMLibrary k] [Biv (Space k)] [Orientation k] [MatchFlat k]

variable (k) in
lemma grassChowAPI [Grass.API] : GrassChowAPI k where
  grass_proper h r := proj_bproper (Grass.projMap h.isFinite r)
    (Grass.smooth_π h r).locallyFinitePresentation
  grass_smooth h r := qp_bsmooth (Grass.projMap h.isBundle.isFinite r).quasiProjMap
    (Grass.smooth_π h.isBundle r) (Grass.fibersPureDim_π h r)

end

open WP QC

variable [AmpleAPI] [WP.API]

section
variable [AffineLimitLaw] {I : Type} [Fintype I]

private lemma wp_stage (t : Tower X) (w : Weights I) {E : I → QC X} {n : I → ℕ}
    (h : ∀ i, (E i).HasRank (n i)) :
    ∃ s : t.Stage (π w E), Quality false s.g (∑ i, n i) := by
  choose j F r e using (fun i => t.limit.law.lift_bundle_rank (h i))
  obtain ⟨l,hl⟩ := (Set.finite_range j).bddAbove
  have a (i) : j i ≤ l := hl (Set.mem_range_self i)
  let G i := (pull (t.sys.map (a i))).obj (F i)
  have rg i : (G i).HasRank (n i) := (r i).pull _
  let d i : (pull (t.proj l)).obj (G i) ≅ E i :=
    pullEq (t.limit.comm (a i)) _ ≪≫ (e i).some
  let m : WP.Arrow (t.proj l) E G :=
    .linear (fun i => .of_isIso (d i).hom)
  have g := WP.geometry w (fun i => (rg i).isBundle)
  have := QuasiProjMap.qp_of_target (f := π w G)
    ⟨g.proper_π.finiteType,_,g.relAmple⟩
  refine ⟨⟨l,_,π w G,m.map w,m.isPullback w ?_⟩,g.flat_π,g.pure_π rg,by simp⟩
  intro i
  change IsIso (prodHom (𝟙 _) (d i).hom)
  exact ⟨prodHom (𝟙 _) (d i).inv,by ext; simp,by ext; simp⟩

lemma wp_rflat (w : Weights I) {E : I → QC X} {n : I → ℕ}
    (h : ∀ i, (E i).HasRank (n i)) : RFlat false (π w E) (∑ i, n i) := by
  refine ⟨(WP.geometry w (fun i => (h i).isBundle)).finitePresentation_π.locallyFinitePresentation.representable.relZariski,?_⟩
  intro T U t u v f sq
  obtain ⟨s,r⟩ := wp_stage t w (E := WP.pulled u E) (fun i => (h i).pull u)
  obtain ⟨b,p,_⟩ := map_pb sq (WP.isPullback w u E) (Category.id_comp u)
  exact ⟨⟨s.i,s.obj,s.g,b ≫ s.q,by simpa only [Category.id_comp] using p.paste_horiz s.sq⟩,r⟩

end

variable [ChowField k] [TargetLocal (k := k) Affine]

variable (k) in
lemma wpFlatAPI [AffineSpreadLaw] [PerfectAmpleAPI] [TowerAPI k]
    [ChowBM k] [BMLibrary k] [Biv (Space k)] [Orientation k] [MatchFlat k] :
    WPFlatAPI k where
  bproper w _ h := by
    have g := WP.geometry w h
    exact proj_bproper ⟨g.proper_π,_,g.relAmple⟩
      g.finitePresentation_π.locallyFinitePresentation
  bflat w _ _ h := MatchFlat.flat.mpr (wp_rflat w h)

end ChowBuild
end OAI.NumberTheory.Langlands.AG
