module

public import OAI.NumberTheory.Langlands.AG.Higher.Plot

/-!
# Constructible subsets are determined by their trace on k-points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher

open Langlands
open _root_.CategoryTheory Space

open _root_.Topology TopologicalSpace
open scoped RatTopology

variable {k : Type} [Field k] {X Y : Space k}
    {S T : Set X.Pt} {s t : Set X.BasePts}

lemma rat_cont (X : Space k) : Continuous (ratPt (X:=X)) := continuous_induced_dom

lemma veil_closed (s : Set X.BasePts) : IsClosed (veil s) := isClosed_closure

lemma tr_pre (f : X ⟶ Y) (S) : tr (ptMap f ⁻¹' S) = f.app ⁻¹' tr S := rfl

lemma tr_mono (h : S ⊆ T) : tr S ⊆ tr T := Set.preimage_mono h

lemma sub_veil (s : Set X.BasePts) : s ⊆ tr (veil s) :=
  fun x hx => subset_closure ⟨x,hx,rfl⟩

lemma veil_mono (h : s ⊆ t) : veil s ⊆ veil t := closure_mono (Set.image_mono h)

lemma veil_le (h : IsClosed S) : veil s ⊆ S ↔ s ⊆ tr S :=
  ⟨fun h' => (sub_veil _).trans (tr_mono h'), fun h' => closure_minimal (Set.image_subset_iff.mpr h') h⟩

lemma veil_closure (s : Set X.BasePts) : veil (closure s) = veil s :=
  ( (veil_le (veil_closed s)).mpr (closure_minimal (sub_veil s)
    ((veil_closed s).preimage (rat_cont X))) ).antisymm (veil_mono subset_closure)

lemma tr_veil (s : Set X.BasePts) : tr (veil s) = closure s :=
  (IsInducing.closure_eq_preimage_closure_image
    (f:= ratPt (X:=X)) ⟨rfl⟩ _).symm

lemma rat_app (f : X ⟶ Y) : Continuous (f.app (A:=CommAlgCat.of k k)) :=
  continuous_induced_rng.mpr ((continuous_ptMap f).comp (rat_cont X))

section
variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
  [NoetherianSpace α] {u : Set α} {v : Set β}

lemma any_retro (u : Set α) : IsRetrocompact u :=
  fun _ _ _ => NoetherianSpace.isCompact _

lemma _root_.OAI.NumberTheory.Langlands.IsOpen.cstr (h : IsOpen u) : IsConstructible u :=
  (any_retro u).isConstructible h

lemma _root_.OAI.NumberTheory.Langlands.IsClosed.cstr (h : IsClosed u) : IsConstructible u := by
  simpa using h.isOpen_compl.cstr.compl

lemma _root_.OAI.NumberTheory.Langlands.IsLocallyClosed.cstr (h : IsLocallyClosed u) : IsConstructible u := by
  obtain ⟨_,_,o,c,rfl⟩ := h
  exact o.cstr.inter c.cstr

lemma _root_.OAI.NumberTheory.Langlands.Topology.IsConstructible.pre_noeth {f : α → β} (h : IsConstructible v)
    (hf : Continuous f) : IsConstructible (f ⁻¹' v) :=
  h.preimage hf (fun _ _ _ => any_retro _)
end

variable [BM (Space k)] [PlotAPI k] [Good X]

lemma rat_emb (X : Space k) [Good X] : IsEmbedding (ratPt (X:=X)) :=
  ⟨⟨rfl⟩, PlotAPI.inj X⟩

namespace RatTopology
scoped instance rat_noeth : NoetherianSpace X.BasePts :=
  (rat_emb X).noetherianSpace

lemma preRat (x : X.BasePts) : ratPt ⁻¹' {ratPt x} = {x} := Set.ext fun _ => (PlotAPI.inj X).eq_iff

scoped instance rat_t1 : T1Space X.BasePts :=
  ⟨fun x => by simpa only [preRat]
    using (PlotAPI.rat_closed x).preimage (rat_cont X)⟩
end RatTopology

open scoped RatTopology

lemma tr_singleton (x : X.BasePts) : tr {ratPt x} = {x} := RatTopology.preRat x

lemma tc (h : IsConstructible S) : IsConstructible (tr S) :=
  h.pre_noeth (rat_cont X)

lemma of_tr_sub (h : IsConstructible S) (h' : IsConstructible T) (hh : tr S ⊆ tr T) :
    S ⊆ T := by
  by_contra hne
  obtain ⟨_,hx,hx'⟩ := PlotAPI.enough (h.sdiff h') (Set.sdiff_nonempty.mpr hne)
  exact hx' (hh hx)

lemma of_tr (h : IsConstructible S) (h' : IsConstructible T) (hh : tr S = tr T) :
    S = T := (of_tr_sub h h' hh.subset).antisymm (of_tr_sub h' h hh.symm.subset)

lemma veil_tr (h : IsConstructible S) : veil (tr S) = closure S :=
  ((veil_le isClosed_closure).mpr (tr_mono subset_closure)).antisymm
    (closure_minimal (of_tr_sub h (veil_closed _).cstr (sub_veil _)) (veil_closed _))

lemma coat_tr (h : IsConstructible S) : coat (tr S) = S := by
  have ex : ∃ T, IsConstructible T ∧ tr T = tr S := ⟨S,h,rfl⟩
  rw [coat, dite_eq_left ex]
  exact of_tr ex.choose_spec.1 h ex.choose_spec.2

lemma coat_c (s : Set X.BasePts) : IsConstructible (coat s) := by
  rw [coat]; split
  · rename_i ex; exact ex.choose_spec.1
  · exact (veil_closed _).cstr

lemma tr_coat (h : IsConstructible s) : tr (coat s) = s := by
  suffices ∃ S, IsConstructible S ∧ tr S = s by
    obtain ⟨_,c,rfl⟩ := this; rw [coat_tr c]
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact _ o _ =>
    obtain ⟨_,u,e⟩ := o
    exact ⟨_, u.cstr, e⟩
  | union _ _ _ _ ih jh =>
    obtain ⟨_,a,rfl⟩ := ih; obtain ⟨_,b,rfl⟩ := jh
    exact ⟨_,a.union b,rfl⟩
  | compl _ _ ih =>
    obtain ⟨_,a,rfl⟩ := ih
    exact ⟨_,a.compl,rfl⟩

lemma coat_closed (h : IsClosed s) : IsClosed (coat s) := by
  rw [← h.closure_eq, ← tr_veil, coat_tr (veil_closed _).cstr]
  exact veil_closed _

lemma coat_open (h : IsOpen s) : IsOpen (coat s) := by
  obtain ⟨_,o,rfl⟩ := h
  rw [← tr, coat_tr o.cstr]
  exact o

lemma coat_inter (h : IsConstructible s) (g : IsConstructible t) :
    coat (s ∩ t) = coat s ∩ coat t := by
  refine of_tr (coat_c _) ((coat_c _).inter (coat_c _)) ?_
  rw [tr_coat (h.inter g)]
  change _ = tr (coat s) ∩ tr (coat t)
  rw [tr_coat h,tr_coat g]

lemma coat_lc (h : IsLocallyClosed s) : IsLocallyClosed (coat s) := by
  obtain ⟨_,_,o,c,rfl⟩ := h
  exact ⟨_, _,coat_open o,coat_closed c,coat_inter o.cstr c.cstr⟩

lemma loc_good (h : IsLocallyClosed s) : Good (loc s) :=
  PlotAPI.locus_good (coat_lc h)

lemma coat_sub (hs : IsConstructible s) (ht : IsConstructible t) (h : s ⊆ t) :
    coat s ⊆ coat t :=
  of_tr_sub (coat_c _) (coat_c _) (by rwa [tr_coat hs,tr_coat ht])

variable [Good Y]

lemma tr_image (f : X ⟶ Y) (h : IsConstructible S) :
    tr (ptMap f '' S) = f.app '' tr S := by
  ext y
  constructor
  · rintro ⟨x,hx,eq⟩
    obtain ⟨x', hx', e⟩ := PlotAPI.enough (h.inter ((PlotAPI.rat_closed y).cstr.pre_noeth
      (continuous_ptMap f))) ⟨x,hx,eq⟩
    exact ⟨x',hx',PlotAPI.inj Y e⟩
  · rintro ⟨_,hx,rfl⟩
    exact ⟨_,hx,rfl⟩

lemma c_image (f : X ⟶ Y) (h : IsConstructible s) :
    IsConstructible (f.app '' s) := by
  rw [←tr_coat h,←tr_image f (coat_c _)]
  exact tc (PlotAPI.image f (coat_c _))

omit [Good Y] in
lemma c_pre (f : X ⟶ Y) {u : Set Y.BasePts} (h : IsConstructible u) :
    IsConstructible (f.app ⁻¹' u) :=
  h.pre_noeth (rat_app f)

lemma coat_image (f : X ⟶ Y) (h : IsConstructible s) :
    coat (f.app '' s) = ptMap f '' coat s :=
  of_tr (coat_c _) (PlotAPI.image f (coat_c _)) <| by
    rw [tr_coat (c_image f h),tr_image f (coat_c _),tr_coat h]

lemma coat_pre (f : X ⟶ Y) {u : Set Y.BasePts} (h : IsConstructible u) :
    coat (f.app ⁻¹' u) = ptMap f ⁻¹' coat u :=
  of_tr (coat_c _) ((coat_c _).pre_noeth (continuous_ptMap f)) <| by
    rw [tr_coat (c_pre f h),tr_pre, tr_coat h]

omit [BM (Space k)] [PlotAPI k] [Good X] [Good Y] in
lemma cross_pre (s : Set X.BasePts) (u : Set Y.BasePts) :
    cross s u = prod.fst.app ⁻¹' s ∩ prod.snd.app ⁻¹' u := rfl

lemma c_cross {u : Set Y.BasePts} (hs : IsConstructible s) (hu : IsConstructible u) :
    IsConstructible (cross s u) :=
  (c_pre prod.fst hs).inter (c_pre prod.snd hu)
