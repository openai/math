module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Pieces
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.NoetherianConnected
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Connected component decomposition
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false


theorem componentCover {K : Type} [Field K] {X : Over (spec K)} (h : SP X) :
    ∃ c : Components X, ∀ i, ClosedImm (c.inc i).left := by
  have : IsNoetherianRing (CommAlgCat.of ℤ K) := inferInstanceAs (IsNoetherianRing K)
  have := h.proper.finiteType.noetherian
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents X.left.Pt)
  let u (i : Fin n) := ConnectedComponents.mk ⁻¹' {e.symm i}
  have ou i : IsClopen (u i) :=
    ⟨(isClosed_discrete _).preimage ConnectedComponents.continuous_coe,
     (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  have cu i : _root_.IsConnected (u i) := by
    obtain ⟨x,ex⟩ := ConnectedComponents.surjective_coe (e.symm i)
    unfold u
    rw [← ex, connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  let Y i := Over.mk ((X.left.onSet (u i)).ι ≫ X.hom)
  let f i : Y i ⟶ X := Over.homMk _ rfl
  have r i : Set.range (ptMap (f i).left) = u i := range_ptMap_onSet _
  have op i : OpenImm (f i).left := openImm_onSet (ou i).isOpen
  have cl i : ClosedImm (f i).left :=
    (op i).immersion.closedImm (by rw [r]; exact (ou i).isClosed)
  refine ⟨⟨Fin n, Y, f, ⟨op,?_,?_⟩, ?_, h⟩, cl⟩
  · intro i j hij
    rw [r,r]
    exact Set.disjoint_left.mpr fun _ hi hj =>
      hij (e.symm.injective (Eq.trans (Eq.symm hi) hj))
  · intro x
    refine ⟨e (ConnectedComponents.mk x),?_⟩
    rw [r]
    exact (e.symm_apply_apply _).symm
  · intro i
    have oc := (op i).pt
    refine ⟨⟨(show Smooth (f i).left from (op i).locally _).comp h.smooth,
      (cl i).finiteMap.proper.comp h.proper⟩, connectedSpace_iff_univ.mpr ?_⟩
    have a := cu i
    rw [← r] at a
    simpa using a.preimage_of_isOpenMap oc.injective oc.isOpenMap subset_rfl


variable {K R : Type} [Field K] [Field R]

lemma Basic.connected_reflect {T : HTheory K R} (h : T.Basic)
    {X : Over (spec K)} (hx : SP X) (g : (T.H X).Connected) :
    ConnectedSpace X.left.Pt := by
  obtain ⟨c,-⟩ := componentCover hx
  obtain ⟨a⟩ : Nonempty c.ι := by
    by_contra hh
    have : (1 : R) = 0 := g.1 (h.components_ext c (fun i => (hh ⟨i⟩).elim))
    exact one_ne_zero this
  have k i := h.connected (c.sp i) (c.csp i).conn
  obtain ⟨r,er⟩ := g.2 (h.insert c a (T.H _).one)
  have r1 : r = 1 := by
    apply (k a).1
    simpa [h.pull_insert] using congrArg (T.pull (c.inc a) 0) er
  have u (i : c.ι) : i = a := by
    by_contra hin
    have r0 : r = 0 := by
      apply (k i).1
      simpa [h.pull_insert_other c (Ne.symm hin)] using congrArg (T.pull (c.inc i) 0) er
    exact one_ne_zero (r1.symm.trans r0)
  have := (c.csp a).conn
  apply Function.Surjective.connectedSpace _ (continuous_ptMap (c.inc a).left)
  intro x
  obtain ⟨i,hi⟩ := c.pieces.cover x
  rwa [u i] at hi

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
