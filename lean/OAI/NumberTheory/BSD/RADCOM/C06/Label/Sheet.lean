module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.SheetDefs
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.ArrCont
public import OAI.NumberTheory.BSD.RADCOM.Cat.Projector

/-!
# Labels in a sheet: ranked ring, event projectors and cuts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical

namespace Sheet.Ob.Hom

open OAI.NumberTheory.HeckeWeil.AR Arr
variable {C : Sheet} {X : C.Ob}

lemma proj {p : X.End} (h : IsIdempotentElem p) : p.arr.Proj X :=
  ⟨p.on, congrArg Hom.arr h⟩

lemma im_le_ker {p q : X.End} (h : q * p = 0) : p.arr.im ≤ q.arr.ker := by
  rintro _ ⟨x,_,rfl⟩
  have hh := congrArg (fun f : X.End ↦ f.arr x) h
  rw [Arr.mem_ker, q.on.src]
  exact ⟨p.on.apply_mem _, hh⟩

variable [C.Length] [C.Ranked]

lemma rr_eq (p : X.End) : rr p = len p.arr := p.dist_zero

@[simp] lemma rr_one (X : C.Ob) : rr (1 : X.End) = X.rk := by
  rw [rr_eq, arr_one]
  simp

instance : RankedRing (X.Hom X) where
  rr_sub_eq_dist p q := (rr_eq _).trans (p.dist_eq q).symm
  rr_mul_le_left p q := by rw [rr_eq, rr_eq]; apply len_comp_le_left
  rr_mul_le_right p q := by rw [rr_eq, rr_eq]; apply len_comp_le_right
  rr_add_of_orthogonal {p q} hp hq ho ho' := by
    have hd := (proj hp).disjoint.mono_right (im_le_ker ho)
    have he := (proj hp).on_im.add (proj hq).on_im (im_le_ker ho) (im_le_ker ho')
    have h := OAI.NumberTheory.HeckeWeil.AR.len_val p.arr.im q.arr.im
    rw [hd.eq_bot, ← he.im] at h
    rw [rr_eq, rr_eq, rr_eq, arr_add]
    simpa using h

end Sheet.Ob.Hom


namespace Label
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} [C.Length] [C.Ranked] {X Y Z : C.Ob}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

variable (L : Label X.End α)


attribute [wt] src_proj tgt_proj

lemma isProj (s) : (L.proj s).Proj X := Ob.Hom.proj (L.event_idem s)

lemma projOn (s) : (L.proj s).ProjOn X (L.cut s) := (L.isProj s).on_im

@[wt] lemma cut_le_full (s) : L.cut s ≤ X.full := (L.projOn s).le_full

@[simp] lemma proj_empty : L.proj ∅ = X.zero X := by rw [proj, event_empty]; rfl
@[simp] lemma proj_univ : L.proj univ = X.id := by rw [proj, event_univ]; rfl
@[simp] lemma cut_empty : L.cut ∅ = ⊥ := by rw [cut, proj_empty]; simp
@[simp] lemma cut_univ : L.cut univ = X.full := by rw [cut, proj_univ]; simp

lemma mem_cut {s x} : x ∈ L.cut s ↔ L.proj s x = x := (L.projOn s).mem_iff

lemma proj_mem (s x) : L.proj s x ∈ L.cut s := (L.projOn s).mem x

lemma proj_comm (s t) : L.proj s ⊚ L.proj t = L.proj t ⊚ L.proj s :=
  congrArg Ob.Hom.arr (L.event_commute s t).eq

lemma proj_map_cut_le (s t) : (L.proj s).map (L.cut t) ≤ L.cut t := by
  apply Arr.map_le_iff.mpr
  intro x hx
  rw [mem_cut] at *
  simpa [hx] using Arr.congr_apply (L.proj_comm t s) x

lemma proj_map_cut (s t) : (L.proj s).map (L.cut t) = L.cut t ⊓ L.cut s :=
  (L.isProj s).map_eq_inf (L.proj_map_cut_le s t)

@[simp] lemma len_cut (s) : len (L.cut s) = len (L.proj s) := rfl

lemma rr_event (s) : rr (L.event s) = len (L.proj s) := Ob.Hom.rr_eq _

variable {s t : Set α}

lemma len_proj (hs : MeasurableSet s) : len (L.proj s) = L.law.real s :=
  (L.rr_event s).symm.trans (L.law_real hs).symm

lemma proj_nonmeas (hs : ¬ MeasurableSet s) : L.proj s = X.zero X :=
  congrArg Ob.Hom.arr (L.event_nonmeas hs)

lemma cut_nonmeas (hs : ¬ MeasurableSet s) : L.cut s = ⊥ := by
  rw [cut, L.proj_nonmeas hs]; simp

lemma proj_compl (hs : MeasurableSet s) : L.proj sᶜ = X.id - L.proj s :=
  congrArg Ob.Hom.arr (L.event_compl hs)

lemma proj_compl_rest (hs : MeasurableSet s) : L.proj sᶜ = (L.proj s).rest := by
  rw [L.proj_compl hs, Arr.rest, src_proj]

lemma ker_proj (hs : MeasurableSet s) : (L.proj s).ker = L.cut sᶜ := by
  rw [cut, L.proj_compl_rest hs, (L.isProj s).im_rest]

lemma cut_disjoint_compl (hs : MeasurableSet s) : Disjoint (L.cut s) (L.cut sᶜ) := by
  rw [← L.ker_proj hs]; exact (L.isProj s).disjoint

lemma cut_sup_compl (hs : MeasurableSet s) : L.cut s ⊔ L.cut sᶜ = X.full := by
  rw [← L.ker_proj hs]; exact (L.isProj s).sup

lemma proj_inter (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.proj (s ∩ t) = L.proj s ⊚ L.proj t :=
  congrArg Ob.Hom.arr (L.event_inter hs ht)

lemma cut_inter (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.cut (s ∩ t) = L.cut s ⊓ L.cut t := by
  rw [cut, L.proj_inter hs ht]
  exact ((L.projOn s).comp (L.projOn t) (L.proj_map_cut_le _ _)).im

lemma proj_union_disjoint (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
    L.proj (s ∪ t) = L.proj s + L.proj t :=
  congrArg Ob.Hom.arr (L.event_union_disjoint hs ht hd)

lemma cut_le_iff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.cut s ≤ L.cut t ↔ s ≤ᵐ[L.law] t := by
  rw [ae_le_set, ← L.event_mul_eq_left hs ht, (L.event_commute s t).eq]
  constructor
  · intro h
    exact Ob.Hom.ext ((L.projOn t).absorb (L.projOn s) h)
  · intro h
    have e : L.cut (t ∩ s) = L.cut s :=
      congrArg (fun p ↦ p.arr.im) ((L.event_inter ht hs).trans h)
    rw [L.cut_inter ht hs] at e
    exact e.ge.trans inf_le_left

lemma cut_mono (ht : MeasurableSet t) (hst : s ⊆ t) : L.cut s ≤ L.cut t := by
  by_cases hs : MeasurableSet s
  · exact (L.cut_le_iff hs ht).mpr (.of_forall hst)
  rw [L.cut_nonmeas hs]
  exact bot_le

lemma cut_disjoint (hd : Disjoint s t) : Disjoint (L.cut s) (L.cut t) := by
  by_cases hs : MeasurableSet s
  · exact (L.cut_disjoint_compl hs).mono_right (L.cut_mono hs.compl hd.subset_compl_left)
  rw [L.cut_nonmeas hs]
  exact disjoint_bot_left

lemma cut_union (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.cut (s ∪ t) = L.cut s ⊔ L.cut t := by
  refine le_antisymm ?_ (sup_le (L.cut_mono (hs.union ht) subset_union_left)
    (L.cut_mono (hs.union ht) subset_union_right))
  rw [show s ∪ t = s ∪ (t \ s) from by ext; simp, cut, L.proj_union_disjoint hs (ht.diff hs) disjoint_sdiff_right]
  exact (Arr.im_add_le ..).trans (sup_le_sup le_rfl (L.cut_mono ht sdiff_subset))

lemma cut_eq_iff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.cut s = L.cut t ↔ s =ᵐ[L.law] t := by
  rw [le_antisymm_iff, L.cut_le_iff hs ht, L.cut_le_iff ht hs]
  exact ⟨fun h ↦ h.1.antisymm h.2, fun h ↦ ⟨h.le,h.ge⟩⟩

lemma proj_eq_iff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.proj s = L.proj t ↔ s =ᵐ[L.law] t :=
  Ob.Hom.arr_injective.eq_iff.trans (L.event_eq_event hs ht)

lemma cut_eq_bot (hs : MeasurableSet s) : L.cut s = ⊥ ↔ L.law s = 0 := by
  rw [← L.cut_empty, L.cut_eq_iff hs .empty, ae_eq_empty]

lemma cut_eq_full (hs : MeasurableSet s) : L.cut s = X.full ↔ ∀ᵐ x ∂L.law, x ∈ s := by
  rw [← L.cut_univ, L.cut_eq_iff hs .univ, eventuallyEqSet_univ]
  rfl

open scoped symmDiff

lemma gap_cut (hs : MeasurableSet s) (ht : MeasurableSet t) :
    gap (L.cut s) (L.cut t) = L.law.real (s \ t) := by
  rw [gap_eq, ← L.cut_inter hs ht, len_cut, len_cut,
    L.len_proj hs, L.len_proj (hs.inter ht)]
  nth_rw 1 [show s \ t = s \ (s ∩ t) from by ext; simp]
  unfold Measure.real
  rw [measure_sdiff inter_subset_left (hs.inter ht).nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono inter_subset_left) (measure_ne_top _ _)]

lemma dist_cut (hs : MeasurableSet s) (ht : MeasurableSet t) :
    dist (L.cut s) (L.cut t) = L.law.real (s ∆ t) := by
  change gap _ _ + gap _ _ = L.law.real ((s \ t) ∪ (t \ s))
  have hd : Disjoint (s \ t) (t \ s) :=
    disjoint_left.mpr fun _ hs ht ↦ hs.2 ht.1
  rw [gap_cut _ hs ht, gap_cut _ ht hs]
  unfold Measure.real
  rw [measure_union hd (ht.diff hs), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

lemma dist_proj (hs : MeasurableSet s) (ht : MeasurableSet t) :
    dist (L.proj s) (L.proj t) = L.law.real (s ∆ t) := L.dist_event hs ht

lemma ext_cut_le {L M : Label X.End α} (h : ∀ s, MeasurableSet s → L.cut s ≤ M.cut s) :
    L = M := by
  refine ext_proj fun s hs ↦ ((M.isProj s).uniq (L.isProj s) (h s hs) ?_).symm
  rw [L.ker_proj hs, M.ker_proj hs]
  exact h _ hs.compl

lemma ext_cut {L M : Label X.End α} (h : ∀ s, MeasurableSet s → L.cut s = M.cut s) :
    L = M := ext_cut_le fun s hs ↦ (h s hs).le

lemma commutes_iff (M : Label X.End β) :
    L.Commutes M ↔ ∀ s t, L.proj s ⊚ M.proj t = M.proj t ⊚ L.proj s :=
  ⟨fun h s t ↦ congrArg Ob.Hom.arr (h s t).eq, fun h s t ↦ Ob.Hom.ext (h s t)⟩

lemma Commutes.proj_comm {L : Label X.End α} {M : Label X.End β}
    (h : L.Commutes M) (s t) :
    L.proj s ⊚ M.proj t = M.proj t ⊚ L.proj s := (commutes_iff _ _).mp h _ _

lemma proj_map {f : α → β} (hf : Measurable f) {s} (hs : MeasurableSet s) :
    (L.map f).proj s = L.proj (f ⁻¹' s) :=
  congrArg Ob.Hom.arr (L.event_map hf hs)

lemma cut_map {f : α → β} (hf : Measurable f) {s} (hs : MeasurableSet s) :
    (L.map f).cut s = L.cut (f ⁻¹' s) := congrArg Arr.im (L.proj_map hf hs)

variable (J : Label X.End (α × β))

lemma proj_fst (hs : MeasurableSet s) :
    J.fst.proj s = J.proj (Prod.fst ⁻¹' s) := J.proj_map measurable_fst hs

lemma proj_snd {s : Set β} (hs : MeasurableSet s) :
    J.snd.proj s = J.proj (Prod.snd ⁻¹' s) := J.proj_map measurable_snd hs

lemma cut_fst (hs : MeasurableSet s) :
    J.fst.cut s = J.cut (Prod.fst ⁻¹' s) := J.cut_map measurable_fst hs

lemma cut_snd {s : Set β} (hs : MeasurableSet s) :
    J.snd.cut s = J.cut (Prod.snd ⁻¹' s) := J.cut_map measurable_snd hs

lemma proj_prod {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    J.proj (s ×ˢ t) = J.fst.proj s ⊚ J.snd.proj t :=
  congrArg Ob.Hom.arr (J.event_prod hs ht)

lemma cut_prod {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    J.cut (s ×ˢ t) = J.fst.cut s ⊓ J.snd.cut t := by
  rw [cut_fst J hs, cut_snd J ht]
  exact J.cut_inter (measurable_fst hs) (measurable_snd ht)

lemma proj_const (x : α) (hs : MeasurableSet s) :
    (const X.End x).proj s = if x ∈ s then X.id else X.zero X := by
  rw [proj, event_const _ hs]; split <;> rfl

lemma cut_const (x : α) (hs : MeasurableSet s) :
    (const X.End x).cut s = if x ∈ s then X.full else ⊥ := by
  rw [cut, proj_const _ hs]; split <;> simp

end Label
end OAI.NumberTheory.BSD.RADCOM
