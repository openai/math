module

public import OAI.NumberTheory.Langlands.AG.Branch.Grounded.Ground
public import OAI.NumberTheory.Langlands.AG.BranchGeometry
public import OAI.NumberTheory.Langlands.AG.SpreadAPI
public import OAI.NumberTheory.Langlands.AG.Projective
import OAI.NumberTheory.Langlands.AG.Invariant
import OAI.NumberTheory.Langlands.AG.Branch.Spread
import OAI.NumberTheory.Langlands.AG.MorphismsRed
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.MorphismsClosed

/-! Ordinary branch models by thickening, spreading, untwisting. -/

namespace OAI.NumberTheory.Langlands.AG.Branch

open Langlands

open _root_.CategoryTheory Space

public lemma grounded (p : ℕ) (k : Type) [Field k] [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [ClassifierExists k] [BranchGeometryAPI k]
    [TargetLocal (k := k) Affine] [AffineSpreadLaw] [AmpleAPI] :
    Grounded p k := by
  intro X Z E hx i q H
  obtain ⟨T, t, _, _, _, ct, _, er, bt, ft, _⟩ := H.thickening (hx.perfection p)
  have ht := H.of_range_eq p ct bt er
  obtain ⟨V, f, n, en, hn, hf⟩ := descend p bt ft
  let π := perfection.proj p X
  have sq := pb.isPullback f π
  let a := pb.lift n (t ≫ q) en
  have ha : PerfectEquiv p a :=
    .of_comp_right hn ((PerfectEquiv.proj p X).base sq.flip)
  obtain ⟨s, hs, es⟩ := IsClassifier.of_perfectEquiv (n := a) (f := pb.snd f π) ht ha (hf.pb_snd π)

  let r := (V.red Set.univ).ι
  have := hf.finiteMap.projMap.quasiProjMap.qp_of_target
  have hr : ClosedImm r := closedImm_red isClosed_univ
  have pr : PerfectEquiv p r := hr.pe_of_surj p (Set.range_eq_univ.mp (range_red _))
  have br := hr.branch.comp hf
  obtain ⟨D, j, r', hd⟩ := ClassifierExists.out br
  let l := pb.snd r (pb.fst f π)
  have pl : PerfectEquiv p l := pr.base (pb.isPullback ..)
  have t' := (pb.isPullback r (pb.fst f π)).paste_vert sq
  have hb := hs.perfectEquiv pl (br.base t')
  obtain ⟨g, u, v⟩ := hd.compare hb t'
  have eb : Set.range (ptMap (l ≫ s)) = Set.range (ptMap i) := by
    rw [← er, ← es, ptMap_comp', ptMap_comp', Set.range_comp, Set.range_comp,
      Set.range_eq_univ.mpr pl.isHomeomorph.surjective, Set.range_eq_univ.mpr ha.isHomeomorph.surjective]
  have qt := br.finiteMap.projMap.quasiProjMap.qp_of_target
  refine ⟨_, D, j, r', qt, reduced_red _, ?_, g, u, _, _, l ≫ s, v, ?_, eb, ?_, ?_⟩
  · rw [hd.w]; exact hd
  · rw [hb.w]; exact hb
  · refine (hb.closedImm.base (pb.isPullback ..).flip).pe_of_surj p ?_
    rw [← Set.range_eq_univ, (pb.isPullback ..).range_ptMap]
    exact Set.preimage_eq_univ_iff.mpr eb.symm.subset
  · refine (H.closedImm.base (pb.isPullback ..)).pe_of_surj p ?_
    rw [← Set.range_eq_univ, (pb.isPullback ..).flip.range_ptMap]
    exact Set.preimage_eq_univ_iff.mpr eb.subset

end OAI.NumberTheory.Langlands.AG.Branch
