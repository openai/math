module
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Induction
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Sheet

/-!
# Labels from cuts

Construct a label from proposed event images respecting finite unions and having lengths
given by a finite measure.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Label
open Sheet Sheet.Ob Sheet.Arr OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory
noncomputable section

variable {C : Sheet} [C.Length] {X : C.Ob} {α : Type*} [MeasurableSpace α]

public structure CutData (X : C.Ob) (ν : Measure α) (u : Set α → C.Cut) : Prop where
  top : u univ = X.full
  union {s t} : MeasurableSet s → MeasurableSet t → u (s ∪ t) = u s ⊔ u t
  size {s} : MeasurableSet s → len (u s) = ν.real s

namespace CutData

variable {ν : Measure α} {u : Set α → C.Cut} {s t : Set α} (h : CutData X ν u)
include h

private def e (_h : CutData X ν u) (s : Set α) : X.End :=
  ⟨X.project (u s) (u sᶜ), by wt⟩

private lemma mono (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) :
    u s ≤ u t :=
  le_sup_left.trans_eq ((h.union hs ht).symm.trans (congrArg u (union_eq_self_of_subset_left hst)))

private lemma sup_compl (hs : MeasurableSet s) : u s ⊔ u sᶜ = X.full := by
  rw [← h.union hs hs.compl, union_compl_self, h.top]

variable [C.Ranked] [IsFiniteMeasure ν]

private lemma disjoint (hs : MeasurableSet s) : Disjoint (u s) (u sᶜ) := by
  have v := len_val (u s) (u sᶜ)
  rw [← h.union hs hs.compl, h.size (hs.union hs.compl), h.size hs, h.size hs.compl] at v
  unfold Measure.real at v
  rw [measure_union disjoint_compl_right hs.compl,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at v
  exact disjoint_iff.mpr (Cut.len_eq_zero.mp (add_eq_right.mp v))

private lemma proj (hs : MeasurableSet s) : (h.e s).arr.ProjOn X (u s) :=
  projOn_project (h.disjoint hs) (h.sup_compl hs)

private lemma ker (hs : MeasurableSet s) : (h.e s).arr.ker = u sᶜ :=
  ker_project (h.disjoint hs) (h.sup_compl hs)

private lemma kills (hs : MeasurableSet s) {x : C.El} (hx : x ∈ u sᶜ) :
    (h.e s).arr x = 0 := (mem_ker.mp ((h.ker hs).symm ▸ hx)).2

private lemma univ_e : h.e univ = 1 :=
  Hom.ext ((h.e _).on.ext (1 : X.End).on fun _ hx =>
    ((h.proj .univ).fix (h.top.symm ▸ hx)).trans (id_apply hx).symm)

private lemma compl_e (hs : MeasurableSet s) : h.e sᶜ = 1 - h.e s := by
  have hr := project_im_ker (h.proj hs).rest
  rw [(h.proj hs).im_rest, (h.proj hs).ker_rest, h.ker hs, (h.proj hs).im] at hr
  apply Hom.ext
  change X.project (u sᶜ) (u sᶜᶜ) = X.id - _
  rw [compl_compl, hr, rest, (h.e _).on.src]

private lemma inter_e (hs : MeasurableSet s) (ht : MeasurableSet t) :
    h.e (s ∩ t) = h.e s * h.e t := by
  have hst := hs.inter ht
  have ht' : u t = u (s ∩ t) ⊔ u (sᶜ ∩ t) := by
    rw [← h.union hst (hs.compl.inter ht), ← union_inter_distrib_right,
      union_compl_self, univ_inter]
  apply Hom.ext
  refine (h.e _).on.ext (h.e s * h.e t).on ?_
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Cut.mem_sup.mp ((h.sup_compl ht).symm ▸ hx)
  change _ = ((h.e s).arr ⊚ (h.e t).arr) _
  rw [comp_apply, map_add, map_add, (h.proj ht).fix ha, h.kills ht hb, add_zero,
    h.kills hst (h.mono ht.compl hst.compl (compl_subset_compl.mpr inter_subset_right) hb),
    add_zero]
  rw [ht'] at ha
  obtain ⟨a, ha₂, c, hc, rfl⟩ := Cut.mem_sup.mp ha
  have hc' : c ∈ u sᶜ := h.mono (hs.compl.inter ht) hs.compl inter_subset_left hc
  rw [map_add, map_add, (h.proj hst).fix ha₂, (h.proj hs).fix (h.mono hst hs inter_subset_left ha₂),
    h.kills hs hc', h.kills hst
      (h.mono hs.compl hst.compl (compl_subset_compl.mpr inter_subset_left) hc')]

private lemma size_e (hs : MeasurableSet s) : ν s = ENNReal.ofReal (rr (h.e s)) := by
  rw [Hom.rr_eq]
  change _ = ENNReal.ofReal (len (h.e s).arr.im)
  rw [(h.proj hs).im, h.size hs, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Construct the label. -/
public def label (h : CutData X ν u) : Label X.End α :=
  ofEvent h.e ν h.univ_e h.compl_e h.inter_e h.size_e

public lemma cut_label (hs : MeasurableSet s) : h.label.cut s = u s := by
  rw [cut, Label.proj, label, event_ofEvent hs]
  exact (h.proj hs).im

public lemma law_label : h.label.law = ν := by
  rw [label]; rfl

end CutData

open Filter MeasurableSpace
open scoped Topology

variable [C.Ranked] (L : Label X.End α)

/-- Extend membership in a closed sublattice from a generating family and complements. -/
public theorem cut_induction {G : Set (Set α)} (hG : generateFrom G = ‹MeasurableSpace α›)
    (P : C.Cut → Prop) (closed : IsClosed {u | P u})
    (join : ∀ ⦃u v⦄, P u → P v → P (u ⊔ v))
    (meet : ∀ ⦃u v⦄, P u → P v → P (u ⊓ v))
    (bot : P ⊥) (top : P X.full)
    (basic : ∀ s ∈ G, P (L.cut s) ∧ P (L.cut sᶜ)) (s) : P (L.cut s) := by
  by_cases hs : MeasurableSet s
  swap
  · rwa [L.cut_nonmeas hs]
  rw [← hG] at hs
  suffices P (L.cut s) ∧ P (L.cut sᶜ) from this.1
  induction hs with
  | basic t ht => exact basic t ht
  | empty => simpa using And.intro bot top
  | compl _ _ ih => rw [compl_compl]; exact ih.symm
  | iUnion s hs ih =>
    have hs (n) : MeasurableSet (s n) := by rw [← hG]; exact hs n
    have ha (n : ℕ) : MeasurableSet (accumulate s n) :=
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hs _
    have pair (n) : P (L.cut (accumulate s n)) ∧ P (L.cut (accumulate s n)ᶜ) := by
      induction n with
      | zero =>
        rw [accumulate_zero_nat]
        exact ih _
      | succ n hn =>
        rw [accumulate_succ, compl_union, L.cut_union (ha _) (hs _),
          L.cut_inter (ha _).compl (hs _).compl]
        exact ⟨join hn.1 (ih _).1, meet hn.2 (ih _).2⟩
    rw [← iUnion_accumulate, compl_iUnion]
    have c := continuous_im.comp (Hom.continuous_arr (X := X) (Y := X))
    constructor
    · exact closed.mem_of_tendsto
        ((c.tendsto _).comp (L.tendsto_event_iUnion ha (monotone_accumulate)))
        (.of_forall fun n => (pair n).1)
    · exact closed.mem_of_tendsto
        ((c.tendsto _).comp (L.tendsto_event_iInter (fun n => (ha n).compl)
          (fun _ _ h => compl_le_compl (monotone_accumulate h))))
        (.of_forall fun n => (pair n).2)

public theorem cut_induction_prod {β : Type*} [MeasurableSpace β] (J : Label X.End (α × β))
    (P : C.Cut → Prop) (closed : IsClosed {u | P u})
    (join : ∀ ⦃u v⦄, P u → P v → P (u ⊔ v))
    (meet : ∀ ⦃u v⦄, P u → P v → P (u ⊓ v))
    (left : ∀ s, P (J.fst.cut s)) (right : ∀ t, P (J.snd.cut t)) :
    ∀ s, P (J.cut s) := by
  refine J.cut_induction gen_prod P closed join meet (by simpa using left ∅)
    (by simpa using left univ) ?_
  rintro _ (⟨s, hs, rfl⟩|⟨t, ht, rfl⟩)
  · rw [← preimage_compl, ← J.cut_fst hs, ← J.cut_fst hs.compl]
    exact ⟨left _, left _⟩
  · rw [← preimage_compl, ← J.cut_snd ht, ← J.cut_snd ht.compl]
    exact ⟨right _, right _⟩

end
end OAI.NumberTheory.BSD.RADCOM.Label
