module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.KUnit
public import OAI.NumberTheory.Langlands.AG.ProjLine
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.EulerBase
public import OAI.NumberTheory.Langlands.AG.ProjSpace.Hyperplane

/-!
# Projective line face class
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

open ProjLine QC WK Op

section
variable [ChowBM k] [Biv (Space k)] [Orientation k] [GrassChowAPI k]

private lemma smooth_pi' (X : Space k) : BSmooth (π X) 1 := by
  simpa using! grass_smooth (free_hasRank X (Fin 2)) 1
end

variable [GBasic k] [GPushAPI k] [CapBundleAPI k]
variable [ChowField k] [ChowBM k] [BMLibrary k] [Biv (Space k)] [QOps k]
variable [Orientation k] [MatchFlat k] [ChowCharge k] [MatchCharge k]
variable [TowerAPI k] [Refinement k] [CapAPI k] [SoberAPI k] [GLengthAPI k] [WindowAPI k]
variable [HomogeneousSeeds (Space k)] [ChowPointAPI k]
variable [QPFlatAPI k] [GrassChowAPI k]
variable [FlatAPI k] [ChargeAPI k]


private lemma face_pt (i : Fin 2) :
    (faceOp (pt k) i).overall = (vb (O1 (pt k)).bund).part 1 := by
  let Z := pt k
  have hp := smooth_pi' Z
  have := hp.qp
  have hc : ClosedImm (face Z i) :=
    ClosedImm.of_comp (by rw [face_π]; exact .of_isIso _) (separated (π Z))
  have hi : Holds (face Z i) (coord Z i).zeroSet := by
    refine ⟨hc,Set.Subset.antisymm ?_ ?_, hc.finiteMap.proper⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨ptMap (faceZeros Z i).hom x,by rw [← ptMap_comp,faceZeros_hom]⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨ptMap (faceZeros Z i).inv x,by rw [← ptMap_comp,faceZeros_inv]⟩
  have ht : TestsAt (face Z i) (kosz (O1 Z) (coord Z i) .rfl) := by
    refine (cap_regular _ (ProjSpace.regular Z i) hi ?_).trans (G.cl_iso _ (faceIso Z i))
    intro _ _
    constructor
    · rintro ⟨x,rfl⟩; exact coord_face i x
    · exact fun h => ⟨_,(eq_face h).symm⟩
  have he : faceOp Z i = (charge (face Z i) _ (kosz (O1 Z) (coord Z i) .rfl)).part 1 := by
    apply hp.strong.cancel hi.carries.rep (face_π Z i)
    rw [faceOp,hp.strong.then_divide hi.carries.rep]
    exact (ht.unit hi hp).symm
  rw [he,overall,← part_post _ hi.carries.proper (.id _),
    charge_post hi.carries (.id _) _ _ (Set.subset_univ _),
    enlarge_kosz,kosz_univ,map_sub,charge_one]
  change Op.partₗ (.id _) 1 _ = _
  rw [map_sub]
  exact sub_eq_self.mpr ((HasDegree.one _).part_zero (.id _) (by decide))

variable [MatchC k]

theorem projLine : ProjLineAPI k where
  projLine_smooth := smooth_pi'
  projLine_proper X := grass_proper (free_hasRank X (Fin 2)).isBundle 1
  faceOp_c1 X i := by
    have hp := smooth_pi' (pt k)
    have hi : BProper (face (pt k) i) :=
      BProper.of_comp (by rw [face_π]; exact .id _) hp.rep
    have e := congrArg (A.pull (ProjLine.map (toPt X))) (face_pt i)
    rw [pull_overall _ hi (face_pb _ _),faceOp,
      hp.strong.divide_base hi.rep _ (ProjLine.pb _) _ (face_π _ _) (.id_vert _),
      flatOp_base hp.flat,unit_base,A.pull_apply,part_base _ (.id _),
      ← A.pull_apply,pull_vb] at e
    rw [match_c1]
    exact e

end ChowBuild
end OAI.NumberTheory.Langlands.AG
