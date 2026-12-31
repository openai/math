module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree
import OAI.NumberTheory.Langlands.AG.ClosedReduced

import OAI.NumberTheory.Langlands.AG.ChowDegree

namespace OAI.NumberTheory.Langlands.AG.Space
open _root_.CategoryTheory

variable {k : Type} [Field k] {L X : Space k} [ChartedAPI k]

/-- Isolated point → single-point fiber after restricting. -/
public lemma restrict_fiber_spot (hx : Charted X) (hp : PerfectQP (pt k))
    (hl : PerfectQP L) (hs : Separated (toPt L)) (hx' : Separated (toPt X))
    {g : L ⟶ X} {a : pt k ⟶ L} (h : IsolatedAt g a) :
    ∃ (Y : Space k) (i : Y ⟶ L) (o : pt k ⟶ Y),
      OpenImm i ∧ o ≫ i = a ∧ IsPullback (𝟙 _) o (a ≫ g) (i ≫ g) := by
  obtain ⟨s,hopen,ha,hu⟩ := h
  let i := locus.incl s
  have hi : OpenImm i := openImm_onSet hopen
  let o := locus.lift a (t:=s) (fun x => by rw [eq_basePt x]; exact ha)
  refine ⟨_,i,o,hi,rfl,?_⟩
  let b := a ≫ g
  let f := i ≫ g
  have sq := pb.isPullback b f
  have hz := hp.pb (hl.openImm hi) hx b f
  have hc : ClosedImm b := .of_comp (by exact ClosedImm.of_isIso (𝟙 _)) hx'
  have hd : ClosedImm a := .of_comp (by exact ClosedImm.of_isIso (𝟙 _)) hs
  let j := pb.lift (f:=b) (g:=f) (𝟙 _) o (by rw [Category.id_comp]; rfl)
  have hd' : ClosedImm o := .of_comp hd (.of_mono i)
  have : Mono (pb.snd b f) := (hc.base sq).mono
  have hj : ClosedImm j := .of_comp hd' (.of_mono (pb.snd b f))
  have : IsIso j := by
    refine hj.isIso_of_reduced hz.charted.reduced (fun x => ⟨basePt k,?_⟩)
    apply (hc.base sq).pt.injective
    apply hi.pt.injective
    rw [← ptMap_comp j,← ptMap_comp]
    symm
    apply hu _ (locus.mem _)
    rw [← ptMap_comp, ← ptMap_comp,← sq.w, ptMap_comp, eq_basePt (ptMap _ _)]
    exact bpt_comp a g
  apply sq.of_iso (asIso j).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (Subsingleton.elim ..)
  · rw [← cancel_epi j]
    simp; rfl
  · simp [b]
  · simp [f]

end OAI.NumberTheory.Langlands.AG.Space
