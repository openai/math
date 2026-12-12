module

public import OAI.AlgebraicGeometry.ZilberPink.AG.QCart
public import OAI.AlgebraicGeometry.ZilberPink.AG.QConj
public import OAI.AlgebraicGeometry.ZilberPink.AG.Avoidance

/-!
# qsupp is an open quotient for the Zariski topology

Defined constructible sets descend to qmodel.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X : Type} [Var X] [QForm X]
  {s t : Set X} {A : Set (qmodel X).X}

attribute [local instance high] zar

lemma zk_preimage_qsupp (hA : IsConstructible A) : ZK (qsupp ⁻¹' A) :=
  constr_preimage zcontinuous_qsupp hA

lemma sch_preimage_qsupp (hA : IsConstructible A) :
    sch (qsupp ⁻¹' A) = (qcart X).hom ⁻¹' A :=
  sch_preimage_supp (constr_preimage (qcart X).hom.continuous hA)

lemma exists_match_qsupp (p : (model X).X)
    {ι : Type*} [Countable ι] {a : ι → Set X} (ha : ∀ i, ZK (a i)) :
    ∃ x, qsupp x = (qcart X).hom p ∧ ∀ i, x ∈ a i ↔ p ∈ sch (a i) := by
  let I := {s : Set (qmodel X).X | IsOpen s}
  have : Countable I := countable_isOpen _
  obtain ⟨x,hx⟩ := exists_match_sch p
    (a := Sum.elim a (fun s : I => qsupp ⁻¹' s.val)) (by
      rintro (i | s)
      · exact ha i
      · exact zk_preimage_qsupp (constr_open s.property))
  refine ⟨x,Inseparable.eq (inseparable_iff_forall_isOpen.mpr ?_),fun i => hx (.inl i)⟩
  intro s hs
  have k : qsupp x ∈ s ↔ p ∈ sch (qsupp ⁻¹' s) := hx (.inr ⟨s,hs⟩)
  rwa [sch_preimage_qsupp (constr_open hs)] at k

lemma qsch_eq (hs : ZK s) : qsch s = (qcart X).hom '' sch s := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨supp x,show x ∈ supp ⁻¹' sch s from hs.preimage_sch.symm ▸ hx,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨x,h,k⟩ := exists_match_qsupp p (fun _ : Unit => hs)
    exact ⟨x,(k ()).mpr hp,h⟩

lemma qsupp_surjective : Function.Surjective (qsupp (X := X)) := by
  rw [← Set.range_eq_univ, ← image_univ, ← qsch,
      qsch_eq zk_univ, sch_univ, image_univ, Set.range_eq_univ]
  exact (qcart X).hom.surjective

lemma qsupp_isOpenMap : IsOpenMap (qsupp (X := X)) := by
  intro s (hs : ZO s)
  rw [← qsch, qsch_eq hs.zk]
  exact (qcart X).hom.isOpenMap _ hs.sch_open

lemma qsupp_isQuotientMap : IsQuotientMap (qsupp (X := X)) :=
  qsupp_isOpenMap.isQuotientMap zcontinuous_qsupp qsupp_surjective

lemma qsch_preimage_qsupp : qsch (qsupp ⁻¹' A) = A :=
  image_preimage_eq _ qsupp_surjective

lemma zcl_preimage_qsupp : zcl (qsupp ⁻¹' A) = qsupp ⁻¹' closure A :=
  (qsupp_isOpenMap.preimage_closure_eq_closure_preimage zcontinuous_qsupp A).symm

lemma zc_preimage_qsupp : ZC (qsupp ⁻¹' A) ↔ IsClosed A :=
  qsupp_isQuotientMap.isClosed_preimage

lemma zo_preimage_qsupp : ZO (qsupp ⁻¹' A) ↔ IsOpen A :=
  qsupp_isQuotientMap.isOpen_preimage

lemma zlc_preimage_qsupp : ZLC (qsupp ⁻¹' A) ↔ IsLocallyClosed A := by
  rw [ZLC, isLocallyClosed_iff_isOpen_coborder, isLocallyClosed_iff_isOpen_coborder,
      coborder_preimage qsupp_isOpenMap zcontinuous_qsupp, qsupp_isQuotientMap.isOpen_preimage]

lemma zk_preimage_qsupp_iff : ZK (qsupp ⁻¹' A) ↔ IsConstructible A := by
  refine ⟨?_,zk_preimage_qsupp⟩
  intro h
  induction hn : dimZ (qsupp ⁻¹' A) using Nat.strong_induction_on generalizing A with
  | h n ih =>
    suffices k : IsConstructible (closure A \ A) by
      simpa [sdiff_sdiff_right_self, inter_eq_right.mpr subset_closure] using
        (constr_closed (isClosed_closure (s := A))).sdiff k
    rcases (closure A \ A).eq_empty_or_nonempty with e|e
    · rw [e]
      exact .empty
    have b : qsupp ⁻¹' (closure A \ A) = zcl (qsupp ⁻¹' A) \ qsupp ⁻¹' A :=
      by rw [zcl_preimage_qsupp, preimage_sdiff]
    refine ih _ ?_ ?_ rfl
    · rw [b,← hn]
      refine dimZ_boundary_lt h ?_
      rw [← b]
      exact e.preimage qsupp_surjective
    · rw [b]
      exact zc_zcl.zk.sdiff h

lemma Defined.qsch_zcl (h : Defined s) : qsch (AG.zcl s) = closure (qsch s) := by
  conv_lhs => rw [← h.preimage_qsch, zcl_preimage_qsupp, qsch_preimage_qsupp]

lemma ZC.qsch_closed (hs : ZC s) (h : Defined s) : IsClosed (qsch s) := by
  rwa [← zc_preimage_qsupp, h.preimage_qsch]

lemma ZO.qsch_open (hs : ZO s) (h : Defined s) : IsOpen (qsch s) := by
  rwa [← zo_preimage_qsupp, h.preimage_qsch]

lemma ZLC.qsch_lc (hs : ZLC s) (h : Defined s) : IsLocallyClosed (qsch s) := by
  rwa [← zlc_preimage_qsupp, h.preimage_qsch]

lemma ZK.qsch_constr (hs : ZK s) (h : Defined s) : IsConstructible (qsch s) := by
  rwa [← zk_preimage_qsupp_iff, h.preimage_qsch]

lemma Defined.sch_eq (h : Defined s) (hs : ZK s) :
    sch s = (qcart X).hom ⁻¹' qsch s := by
  rw [← sch_preimage_qsupp (hs.qsch_constr h), h.preimage_qsch]

lemma countable_defined_zk : {s : Set X | ZK s ∧ Defined s}.Countable := by
  apply ((countable_isConstructible _).image (qsupp (X := X) ⁻¹' ·)).mono
  rintro s ⟨hs,h⟩
  exact ⟨_, hs.qsch_constr h, h.preimage_qsch⟩

lemma qsch_image {Y : Type} [Var Y] [QForm Y] {f : X → Y} (hf : QMorph f) :
    qsch (f '' s) = hf.arrow.hom '' qsch s := by
  rw [qsch,qsch,image_image,image_image]
  simp_rw [hf.qsupp]

@[simp] lemma qsch_univ : qsch (univ : Set X) = univ := by
  rw [qsch,image_univ,Set.range_eq_univ]
  exact qsupp_surjective

lemma qsch_range {Y : Type} [Var Y] [QForm Y] {f : X → Y} (hf : QMorph f) :
    qsch (range f) = range hf.arrow.hom := by
  rw [← image_univ, qsch_image hf, qsch_univ, image_univ]

end OAI.AlgebraicGeometry.ZilberPink.AG
