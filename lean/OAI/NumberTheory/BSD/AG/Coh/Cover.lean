module

public import OAI.NumberTheory.BSD.AG.Space.Open
import OAI.NumberTheory.BSD.AG.Space.QCS

/-!
# Induction by number of affine opens

A finite cover of a QCS space by affine opens can be peeled one
member at a time. The union of the remaining opens, and the overlap,
admit covers by fewer affines.
-/

namespace OAI.NumberTheory.BSD.AG
namespace QCS

variable {X Y : Space} {n : ℕ}

@[expose]
public def CoverNum (X : Space) (n : ℕ) : Prop :=
  ∃ U : Fin n → Open X, (∀ i, Affine (U i).space) ∧ ∀ x : Point X, ∃ i, x ∈ U i

public theorem exists_coverNum (X : Space) [QCS X] : ∃ n, CoverNum X n := QCS.cover

public theorem CoverNum.pre (h : CoverNum X n) {f : Hom Y X} (hf : f.IsAff) :
    CoverNum Y n := by
  obtain ⟨U,hU,c⟩ := h
  exact ⟨fun i ↦ f.pre (U i),fun _ ↦ hf.affine_pre _,fun y ↦ c (f.point y)⟩

public theorem CoverNum.empty (h : CoverNum X 0) (x : Point X) : False := by
  obtain ⟨_,_,c⟩ := h
  obtain ⟨i,-⟩ := c x
  exact Fin.elim0 i

private theorem union [QCS X] (U : Fin n → Open X)
    (hU : ∀ i, Affine (U i).space) :
    QCS (⨆ i, U i).space ∧ CoverNum (⨆ i, U i).space n := by
  let V := ⨆ i, U i
  let W i := V.incl.pre (U i)
  have cov (x : Point V.space) : ∃ i, x ∈ W i :=
    show ∃ i, V.incl.point x ∈ U i from
    TopologicalSpace.Opens.mem_iSup.mp x.x.property
  have aff (i) : Affine (W i).space := by
    have hi : (V.incl.restrict (U i)).IsIso := by
      have emb := (V.incl.cart_restrict (U i)).flip.isEmbedding V.isOpenImmersion_incl.toIsEmbedding
      refine emb.isIso (fun y ↦ ?_)
      have h : U i ≤ V := le_iSup U i
      exact ⟨⟨⟨y.val,h y.property⟩,y.property⟩,rfl⟩
    exact hi.affine_iff.mpr (hU i)
  exact ⟨of_isAff_cover W cov aff (fun i ↦ (V.incl.cart_restrict _).isAff (isAff _)),W,aff,cov⟩

public theorem CoverNum.split [QCS X] (h : CoverNum X (n+1)) :
    ∃ U V : Open X, (∀ x, x ∈ U ∨ x ∈ V) ∧ Affine U.space ∧
      QCS V.space ∧ QCS (U ⊓ V).space ∧ CoverNum V.space n ∧ CoverNum (U ⊓ V).space n := by
  obtain ⟨A,aff,cov⟩ := h
  let V := ⨆ i : Fin n, A i.succ
  obtain ⟨q,c⟩ := union (fun i : Fin n ↦ A i.succ) (fun i ↦ aff i.succ)
  have hf : (Open.map (show A 0 ⊓ V ≤ V from inf_le_right)).IsAff :=
    ((A 0).cart_inf V).flip.isAff (isAff _)
  refine ⟨A 0,V,?_,aff 0,q,hf.qcs,c,c.pre hf⟩
  intro x
  obtain ⟨i,hi⟩ := cov x
  cases i using Fin.cases with
  | zero => exact .inl hi
  | succ i => exact .inr (TopologicalSpace.Opens.mem_iSup.mpr ⟨i,hi⟩)

end QCS
end OAI.NumberTheory.BSD.AG
