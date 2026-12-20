module
public import OAI.NumberTheory.BSD.RADCOM.Selector.SheetDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
public import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd

/-!
# Selector cut calculus on a sheet

* `P.cut` preserves meets, joins, disjointness.
* `P.direct` canonical direct decomposition in the finite case.
* `P.Stable U`: U decomposes (for every finite partition). In the finite case
  `P.stable_iff` tests stability on singletons, `h.recompose` decomposes U
  as sum of intersections with the singleton cuts.
* `P.Intertwines Q f`: `f` respects projectors; equivalently maps each
  cut into its counterpart (`P.intertwines_iff`).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Selector

open Set Sheet

variable {C : Sheet} {X Y Z : C.Ob} {α ι : Type*}
  (P : Selector X.End α) {s t : Set α}
  {U V : C.Cut} {x : C.El}

attribute [wt] cut_le_full

theorem proj (s) : (P s).arr.Proj X :=
  ⟨(P s).on, congrArg Ob.Hom.arr (P.mul_self s)⟩

theorem projOn (s) : (P s).arr.ProjOn X (P.cut s) :=
  (P.proj s).on_im

theorem mem_cut : x ∈ P.cut s ↔ (P s).arr x = x :=
  (P.proj s).mem_im

theorem event_map_le (s U) : (P s).arr.map U ≤ P.cut s :=
  (P s).arr.map_le_im _

@[simp] theorem cut_univ : P.cut univ = X.full := by
  simp [cut]

@[simp] theorem cut_empty : P.cut ∅ = ⊥ := by
  simp [cut]

theorem arr_compl (s) : (P sᶜ).arr = (P s).arr.rest := by
  simp [P.event_compl, Arr.rest]

theorem ker_event (s) : (P s).arr.ker = P.cut sᶜ := by
  rw [cut, arr_compl, (P.proj s).im_rest]

theorem map_cut (s t) : (P s).arr.map (P.cut t) = P.cut (s ∩ t) := by
  rw [cut, cut, P.event_inter, Ob.Hom.arr_mul, Arr.im_comp]

theorem cut_mono (h : s ⊆ t) : P.cut s ≤ P.cut t :=
  (show P.cut s = (P t).arr.map (P.cut s) by
    rw [P.map_cut, inter_eq_right.mpr h]).trans_le (P.event_map_le ..)

theorem stable_cut (s) : P.Stable (P.cut s) where
  le_full := P.cut_le_full s
  map_le t := by
    rw [P.map_cut]
    exact P.cut_mono inter_subset_right

variable {P} in
theorem Stable.map_eq (h : P.Stable U) (s) :
    (P s).arr.map U = U ⊓ P.cut s :=
  (P.proj s).map_eq_inf (h.map_le s)

theorem cut_inter (s t) : P.cut (s ∩ t) = P.cut s ⊓ P.cut t := by
  rw [inter_comm, ← P.map_cut, (P.stable_cut s).map_eq t]

theorem disjoint_cut (h : Disjoint s t) : Disjoint (P.cut s) (P.cut t) := by
  rw [disjoint_iff, ← P.cut_inter, disjoint_iff_inter_eq_empty.mp h, P.cut_empty]

theorem stable_bot : P.Stable ⊥ := by simpa only [cut_empty] using P.stable_cut ∅
theorem stable_full : P.Stable X.full := by simpa only [cut_univ] using P.stable_cut univ

namespace Stable
variable {P}

theorem inf (h : P.Stable U) (k : P.Stable V) : P.Stable (U ⊓ V) where
  le_full := inf_le_left.trans h.le_full
  map_le s := le_inf
    (((P s).arr.map_mono inf_le_left).trans (h.map_le s))
    (((P s).arr.map_mono inf_le_right).trans (k.map_le s))

theorem sup (h : P.Stable U) (k : P.Stable V) : P.Stable (U ⊔ V) where
  le_full := sup_le h.le_full k.le_full
  map_le s := by rw [Arr.map_sup]; exact sup_le_sup (h.map_le _) (k.map_le _)

theorem split (h : P.Stable U) (s) :
    U ⊓ P.cut s ⊔ U ⊓ P.cut sᶜ = U := by
  rw [← P.ker_event]
  exact ((P.proj s).stable_iff h.le_full).mp (h.map_le s)

theorem inf_union (h : P.Stable U) (s t) :
    U ⊓ P.cut (s ∪ t) = U ⊓ P.cut s ⊔ U ⊓ P.cut t := by
  apply le_antisymm
  · rw [← (h.inf (P.stable_cut (s ∪ t))).split s]
    refine sup_le_sup (inf_le_inf inf_le_left le_rfl) ?_
    rw [inf_assoc, ← P.cut_inter]
    apply inf_le_inf le_rfl
    apply P.cut_mono
    rintro i ⟨h1, h2⟩
    exact h1.resolve_left h2
  · exact sup_le
      (inf_le_inf le_rfl (P.cut_mono subset_union_left))
      (inf_le_inf le_rfl (P.cut_mono subset_union_right))

theorem sup_inf (h : P.Stable U) (k : P.Stable V) (s) :
    (U ⊔ V) ⊓ P.cut s = U ⊓ P.cut s ⊔ V ⊓ P.cut s := by
  rw [← (h.sup k).map_eq, Arr.map_sup, h.map_eq, k.map_eq]

theorem inf_finset (h : P.Stable U) (s : Finset α) :
    U ⊓ P.cut ↑s = s.sup (fun a ↦ U ⊓ P.cut {a}) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.coe_insert, ← singleton_union, h.inf_union, ih, Finset.sup_insert]

theorem recompose [Fintype α] (h : P.Stable U) :
    Finset.univ.sup (fun a ↦ U ⊓ P.cut {a}) = U := by
  rw [← h.inf_finset, Finset.coe_univ, P.cut_univ, inf_eq_left.mpr h.le_full]

end Stable

theorem cut_union (s t) : P.cut (s ∪ t) = P.cut s ⊔ P.cut t := by
  simpa only [inf_eq_right.mpr (P.cut_le_full _)] using P.stable_full.inf_union s t

theorem cut_finset (s : Finset α) :
    P.cut ↑s = s.sup (fun a ↦ P.cut {a}) := by
  simpa only [inf_eq_right.mpr (P.cut_le_full _)] using P.stable_full.inf_finset s

theorem supIndep_cut (s : Finset α) : s.SupIndep (fun a ↦ P.cut {a}) := by
  intro t _ a _ ha
  rw [← P.cut_finset]
  exact P.disjoint_cut (disjoint_singleton_left.mpr ha)

theorem direct [Fintype α] : Direct X (fun a ↦ P.cut {a}) where
  indep := P.supIndep_cut _
  sup_eq := by rw [← P.cut_finset, Finset.coe_univ, P.cut_univ]

theorem stable_sup {s : Finset ι} {F : ι → C.Cut} (h : ∀ i ∈ s, P.Stable (F i)) :
    P.Stable (s.sup F) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact P.stable_bot
  | @insert i s _ ih =>
    rw [Finset.sup_insert]
    exact (h i (Finset.mem_insert_self ..)).sup
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem stable_of_le_singleton {a} (h : U ≤ P.cut {a}) : P.Stable U where
  le_full := h.trans (P.cut_le_full _)
  map_le s := by
    by_cases ha : a ∈ s
    · exact le_of_eq ((P.proj s).map_of_le
        (h.trans (P.cut_mono (singleton_subset_iff.mpr ha))))
    · apply ((P s).arr.map_mono h).trans
      rw [P.map_cut, disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr ha),
        P.cut_empty]
      exact bot_le

theorem stable_iff [Finite α] (h : U ≤ X.full) :
    P.Stable U ↔ ∀ a, (P {a}).arr.map U ≤ U := by
  refine ⟨fun k _ ↦ k.map_le _, fun k ↦ ⟨h, fun s ↦ ?_⟩⟩
  have hs := s.toFinite
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s ha _ ih =>
    rw [P.event_insert ha, Ob.Hom.arr_add]
    exact (Arr.map_add_le ..).trans (sup_le (k a) ih)

theorem stable_iff_recompose [Fintype α] :
    P.Stable U ↔ Finset.univ.sup (fun a ↦ U ⊓ P.cut {a}) = U := by
  refine ⟨Stable.recompose, fun h ↦ ?_⟩
  rw [← h]
  exact P.stable_sup (fun _ _ ↦ P.stable_of_le_singleton inf_le_right)

section Intertwine
variable (Q : Selector Y.End α) {f : C.Arr}

theorem intertwines_iff (hf : f :ₒ X ⟶ Y) :
    P.Intertwines Q f ↔ ∀ s, f.map (P.cut s) ≤ Q.cut s := by
  have H (s) := (P.proj s).intertwine_iff (Q.proj s) hf
  simp only [im_event, ker_event] at H
  exact ⟨fun h s ↦ ((H s).mp (h.comm s)).1, fun h ↦
    ⟨hf, fun s ↦ (H s).mpr ⟨h s, h _⟩⟩⟩

theorem intertwines_iff_singleton [Finite α] (hf : f :ₒ X ⟶ Y) :
    P.Intertwines Q f ↔ ∀ a, f.map (P.cut {a}) ≤ Q.cut {a} := by
  rw [P.intertwines_iff Q hf]
  refine ⟨fun h _ ↦ h _, fun h s ↦ ?_⟩
  have hs := s.toFinite
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s _ _ ih =>
    rw [← singleton_union, P.cut_union, Q.cut_union, Arr.map_sup]
    exact sup_le_sup (h a) ih

theorem commutes_iff_intertwines (f : X.End) :
    P.Commutes f ↔ P.Intertwines P f.arr :=
  ⟨fun h ↦ ⟨f.on, fun s ↦ congrArg Ob.Hom.arr (h s).symm.eq⟩,
    fun h s ↦ Ob.Hom.ext (h.comm s).symm⟩

theorem intertwines_id : P.Intertwines P X.id :=
  (P.commutes_iff_intertwines 1).mp fun _ ↦ Commute.one_right _

namespace Intertwines
variable {P Q}

theorem map_cut_le (h : P.Intertwines Q f) (s) :
    f.map (P.cut s) ≤ Q.cut s :=
  (P.intertwines_iff Q h.on).mp h s

theorem comp {R : Selector Z.End α} {g : C.Arr}
    (k : Q.Intertwines R g) (h : P.Intertwines Q f) :
    P.Intertwines R (g ⊚ f) where
  on := k.on.comp h.on
  comm s := by
    rw [Arr.comp_assoc, h.comm, ← Arr.comp_assoc, k.comm, Arr.comp_assoc]

theorem stable_map (h : P.Intertwines Q f) (hu : P.Stable U) : Q.Stable (f.map U) where
  le_full := by rw [← h.on.tgt]; exact f.map_le_full _
  map_le s := by
    rw [← Arr.map_comp, ← h.comm, Arr.map_comp]
    exact f.map_mono (hu.map_le s)

theorem map_inf (h : P.Intertwines Q f) (hu : P.Stable U) (s) :
    f.map (U ⊓ P.cut s) = f.map U ⊓ Q.cut s := by
  rw [← hu.map_eq, ← (h.stable_map hu).map_eq, ← Arr.map_comp, h.comm, Arr.map_comp]

theorem stable_comap (h : P.Intertwines Q f) (hu : Q.Stable U) :
    P.Stable (f.comap U) where
  le_full := by rw [← h.on.src]; exact f.comap_le_full _
  map_le s := by
    apply (Arr.map_le_iff_le_comap _).mp
    · rw [← Arr.map_comp, h.comm, Arr.map_comp, Arr.map_comap]
      exact ((Q s).arr.map_mono inf_le_right).trans (hu.map_le _)
    · rw [h.on.src]
      exact (P.event_map_le ..).trans (P.cut_le_full _)

theorem map_cut (h : P.Intertwines Q f) (s) :
    f.map (P.cut s) = f.im ⊓ Q.cut s := by
  rw [← inf_eq_right.mpr (P.cut_le_full s), h.map_inf P.stable_full, ← h.on.src]
  rfl

theorem map_cut_of_epi (h : P.Intertwines Q f) (e : f.Epi) (s) :
    f.map (P.cut s) = Q.cut s := by
  rw [h.map_cut, e.im, h.on.tgt, inf_eq_right.mpr (Q.cut_le_full s)]

theorem stable_im (h : P.Intertwines Q f) : Q.Stable f.im := by
  have k := h.stable_map P.stable_full
  rw [← h.on.src] at k
  exact k

theorem stable_ker (h : P.Intertwines Q f) : P.Stable f.ker :=
  h.stable_comap Q.stable_bot

theorem inv (h : P.Intertwines Q f) (e : f.Iso) : Q.Intertwines P f.inv := by
  have hf := h.on
  apply (Q.intertwines_iff P (by wt)).mpr
  intro s
  rw [← h.map_cut_of_epi e.epi, ← Arr.map_comp, e.inv_comp, Ob.map_id]
  exact inf_le_left

end Intertwines
end Intertwine

theorem ext_cut {P Q : Selector X.End α}
    (h : ∀ s, P.cut s ≤ Q.cut s) : P = Q := by
  have k : P.Intertwines Q X.id := by
    apply (P.intertwines_iff Q (by wt)).mpr
    intro s
    rw [Ob.map_id]
    exact inf_le_left.trans (h s)
  apply ext
  intro s
  apply Ob.Hom.ext
  simpa using k.comm s

end OAI.NumberTheory.BSD.RADCOM.Selector
