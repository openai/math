module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.LimDefs
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Stable
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Extension
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
public import OAI.NumberTheory.BSD.RADCOM.WeakLimit.Portmanteau

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

open Filter MeasureTheory Set
open scoped Topology ENNReal
open Sheet.UP

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] [∀ i, (C i).Ranked]
variable {D : Sheet} [D.Length] [D.Ranked] {F : (UP U C).Map D}
variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
variable {X : ∀ i, (C i).Ob} {Y : D.Ob}

open TopologicalSpace OAI.NumberTheory.HeckeWeil.AR

variable {l l' : F.UPLink} {L : ∀ i, Label (X i).End α} {M : Label Y.End α}
variable {X' : ∀ i, (C i).Ob} {Y' : D.Ob}
variable {L' : ∀ i, Label (X' i).End α} {M' : Label Y'.End α}

namespace Lim

lemma mk' (hp : ∀ s, ContinuitySet M.law s →
    l.Arr l (fun i ↦ (L i).proj s) (M.proj s)) : l.Lim L M where
  src := (hp _ .univ).host.mono fun i hi ↦ hi.src.symm.trans ((L i).src_proj _)
  tgt := (hp _ .univ).src.symm.trans (M.src_proj _)
  proj := hp _

lemma congr (h : l.Lim L M) (hl : ∀ᶠ i in U, (L i).Same (L' i)) (hm : M.Same M') :
    l.Lim L' M' := by
  induction hm using Label.Same.recRefl
  exact mk' fun _ hs ↦ (h.proj hs).congr (hl.mono fun _ hi ↦ hi.proj_eq _)

lemma cut [F.PP] (h : l.Lim L M) {s} (hs : ContinuitySet M.law s) :
    l.Cut (fun i ↦ (L i).cut s) (M.cut s) := (h.proj hs).im

lemma weakLimit [F.PP] [F.LengthPreserving] (h : l.Lim L M) :
    WeakLimit (U : Filter ι) (fun i ↦ (L i).law) M.law := by
  refine WeakLimit.of_real fun s hs ↦ ?_
  simpa only [Label.law_real _ hs.measurableSet, Label.rr_event] using (h.proj hs).len

variable {β : Type*} [TopologicalSpace β] [MeasurableSpace β]

lemma map_ae [OpensMeasurableSpace β] (h : l.Lim L M) {f : α → β}
    (hm : Measurable f) (hc : ∀ᵐ x ∂M.law, ContinuousAt f x) :
    l.Lim (fun i ↦ (L i).map f) (M.map f) := by
  refine mk' fun s hs ↦ ?_
  simp_rw [Label.proj_map _ hm hs.measurableSet]
  rw [M.law_map hm] at hs
  exact h.proj (hs.preimage_ae hm hc)

lemma map [OpensMeasurableSpace α] [BorelSpace β] (h : l.Lim L M)
    {f : α → β} (hf : Continuous f) : l.Lim (fun i ↦ (L i).map f) (M.map f) :=
  h.map_ae hf.measurable (Eventually.of_forall fun _ ↦ hf.continuousAt)

variable [PseudoMetrizableSpace α] [BorelSpace α]

lemma same (h : l.Lim L M) (h' : l.Lim L M') : M.Same M' := by
  obtain rfl := h.tgt; obtain rfl := h'.tgt
  apply Label.Same.of_eq
  refine Label.ext_of_generateFrom (ContinuitySet.generate (M.law + M'.law)).symm fun s hs ↦ ?_
  change ContinuitySet _ _ at hs
  exact Ob.Hom.ext ((h.proj hs.left).unique (h'.proj hs.right))

lemma same_label [Nonempty α] (h : l.Lim L M) : M.Same (l.label L) := by
  obtain rfl := h.tgt
  exact h.same (Label.pick_spec ⟨M,h⟩)

lemma stable [F.PP] (h : l.Lim L M)
    {a : ∀ i, (C i).Cut} {b} (hc : l.Cut a b) (ha : ∀ᶠ i in U, (L i).Stable (a i)) :
    M.Stable b := by
  obtain rfl := h.tgt
  exact Label.stable_of_generateFrom (ContinuitySet.generate M.law).symm hc.le_full fun s hs ↦
    ((h.proj hs).map hc).mono hc (ha.mono fun _ hi ↦ hi.map_le s)

lemma intertwines (h : l.Lim L M) (h' : l'.Lim L' M')
    {f : ∀ i, (C i).Arr} {g} (hf : l.Arr l' f g)
    (ha : ∀ᶠ i in U, (L i).Intertwines (L' i) (f i)) :
    M.Intertwines M' g := by
  obtain rfl := h.tgt; obtain rfl := h'.tgt
  apply Label.intertwines_of_generateFrom (ContinuitySet.generate (M.law + M'.law)).symm hf.on
  intro s hs
  change ContinuitySet _ _ at hs
  exact ((hf.comp (h.proj hs.left)).congr (ha.mono fun _ hi ↦ hi.comm s)).unique
    ((h'.proj hs.right).comp hf)

lemma commutes [PseudoMetrizableSpace β] [BorelSpace β]
    {K : ∀ i, Label (X i).End β} {N : Label Y.End β}
    (h : l.Lim L M) (hk : l.Lim K N) (ha : ∀ᶠ i in U, (L i).Commutes (K i)) :
    M.Commutes N := by
  intro s
  refine N.commute_of_generateFrom (ContinuitySet.generate N.law).symm fun t ht ↦ ?_
  have hw := h.intertwines h (hk.proj ht) (ha.mono fun _ hi ↦ hi.intertwines_proj t)
  exact Ob.Hom.ext (hw.comm s).symm

end Lim

section Existence

variable [PseudoMetrizableSpace α] [BorelSpace α] [F.PP] [F.LengthPreserving]

lemma exists_lim (l : F.UPLink) [CompleteSpace l.tgt.End] (hx : ∀ᶠ i in U, l.src i = X i)
    {μ : Measure α} (hw : WeakLimit (U : Filter ι) (fun i ↦ (L i).law) μ) :
    ∃ M : Label l.tgt.End α, l.Lim L M := by
  have := hw.finite
  let e (s : Set α) : l.tgt.End := ⟨l.arr l (fun i ↦ (L i).proj s), by wt⟩
  have he (s) : l.Arr l (fun i ↦ (L i).proj s) (e s).arr :=
    l.arr_self l (hx.mono fun i hi ↦ by rw [hi]; exact (L i).on_proj s)
  have hgen : Label.OnGen {s | ContinuitySet μ s} e := by
    refine ⟨⟨.empty, fun _ ↦ ContinuitySet.compl, fun _ _ ↦ ContinuitySet.union⟩,
      (ContinuitySet.generate μ).symm, ?_, ?_, ?_⟩
    · exact Ob.Hom.ext ((he univ).unique ((Arr.id_of l hx).congr (by simp)))
    · intro s hs
      change ContinuitySet _ _ at hs
      exact Ob.Hom.ext ((he sᶜ).unique (((Arr.id_of l hx).sub (he s)).congr
        (Eventually.of_forall fun i ↦ ((L i).proj_compl hs.measurableSet).symm)))
    · intro s t hs ht
      change ContinuitySet _ _ at hs ht
      exact Ob.Hom.ext ((he (s ∩ t)).unique (((he s).comp (he t)).congr
        (Eventually.of_forall fun i ↦ ((L i).proj_inter hs.measurableSet ht.measurableSet).symm)))
  have hm (s) (hs : ContinuitySet μ s) : μ s = ENNReal.ofReal (rr (e s)) := by
    refine tendsto_nhds_unique (hw.apply hs) ?_
    simp_rw [Label.law_apply _ hs.measurableSet, Label.rr_event]
    rw [Ob.Hom.rr_eq]
    exact ENNReal.tendsto_ofReal (he s).len
  obtain ⟨M,hμ,hm⟩ := hgen.exists_of_law μ hm
  refine ⟨M, .mk' (fun s hs ↦ ?_)⟩
  rw [hμ] at hs
  rw [← M.arr_event s, hm s hs]
  exact he s

variable (l : F.UPLink) [CompleteSpace l.tgt.End] (hx : ∀ᶠ i in U, l.src i = X i)
include hx

lemma lim_label_of_weakLimit [Nonempty α] {μ : Measure α}
    (hw : WeakLimit (U : Filter ι) (fun i ↦ (L i).law) μ) : l.Lim L (l.label L) :=
  Label.pick_spec (l.exists_lim hx hw)

lemma exists_lim_isCompact [T2Space α] {K : Set α} (hK : IsCompact K)
    (ha : ∀ᶠ i in U, ∀ᵐ x ∂(L i).law, x ∈ K) :
    ∃ M : Label l.tgt.End α, l.Lim L M := by
  have hr := l.rk
  obtain ⟨b,hb⟩ := exists_gt l.tgt.rk
  have h : ∀ᶠ i in U, (L i).law univ ≤ b.toNNReal := by
    filter_upwards [hr.eventually_le_const hb, hx] with i h hx
    rw [hx] at h
    rw [Label.law_univ, Ob.Hom.rr_one]
    exact ENNReal.ofReal_le_ofReal h
  obtain ⟨μ,hw⟩ := WeakLimit.exists_isCompact h hK ha
  exact l.exists_lim hx hw

lemma exists_lim_compact [T2Space α] [CompactSpace α]
    (L : ∀ i, Label (X i).End α) : ∃ M : Label l.tgt.End α, l.Lim L M :=
  l.exists_lim_isCompact hx isCompact_univ (by simp)

lemma lim_label_isCompact [Nonempty α] [T2Space α] {K : Set α} (hK : IsCompact K)
    (ha : ∀ᶠ i in U, ∀ᵐ x ∂(L i).law, x ∈ K) : l.Lim L (l.label L) :=
  Label.pick_spec (l.exists_lim_isCompact hx hK ha)

lemma lim_label [Nonempty α] [T2Space α] [CompactSpace α]
    (L : ∀ i, Label (X i).End α) : l.Lim L (l.label L) :=
  Label.pick_spec (l.exists_lim_compact hx L)

end Existence

section Cut

omit [UPTheory] [TopologicalSpace α]
variable {κ : Type*} [Countable κ] {s : κ → Set α}

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Label.tendsto_cut_iUnion [Preorder κ] (M : Label Y.End α)
    (hs : ∀ i, MeasurableSet (s i)) (hm : Monotone s) :
    Tendsto (fun i ↦ M.cut (s i)) atTop (𝓝 (M.cut (⋃ i, s i))) :=
  ((Arr.continuous_im.comp Ob.Hom.continuous_arr).tendsto _).comp (M.tendsto_event_iUnion hs hm)

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Label.tendsto_cut_iInter [Preorder κ] (M : Label Y.End α)
    (hs : ∀ i, MeasurableSet (s i)) (hm : Antitone s) :
    Tendsto (fun i ↦ M.cut (s i)) atTop (𝓝 (M.cut (⋂ i, s i))) :=
  ((Arr.continuous_im.comp Ob.Hom.continuous_arr).tendsto _).comp (M.tendsto_event_iInter hs hm)

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Label.cut_iUnion_le (M : Label Y.End α) (hs : ∀ i, MeasurableSet (s i))
    {b : D.Cut} (h : ∀ i, M.cut (s i) ≤ b) :
    M.cut (⋃ i, s i) ≤ b := by
  classical
  rw [iUnion_eq_iUnion_finset]
  have hm (t : Finset κ) : MeasurableSet (⋃ i ∈ t, s i) :=
    .iUnion fun _ ↦ .iUnion fun _ ↦ hs _
  apply le_of_tendsto (M.tendsto_cut_iUnion hm (fun _ _ h ↦ biUnion_subset_biUnion_left h))
  apply Eventually.of_forall
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t _ ih =>
    rw [Finset.set_biUnion_insert, M.cut_union (hs i) (hm t)]
    exact sup_le (h i) ih

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Label.le_cut_iInter (M : Label Y.End α) (hs : ∀ i, MeasurableSet (s i))
    {b : D.Cut} (hb : b ≤ Y.full) (h : ∀ i, b ≤ M.cut (s i)) :
    b ≤ M.cut (⋂ i, s i) := by
  classical
  rw [iInter_eq_iInter_finset]
  have hm (t : Finset κ) : MeasurableSet (⋂ i ∈ t, s i) :=
    .iInter fun _ ↦ .iInter fun _ ↦ hs _
  apply ge_of_tendsto (M.tendsto_cut_iInter hm (fun _ _ h ↦ biInter_subset_biInter_left h))
  apply Eventually.of_forall
  intro t
  induction t using Finset.induction_on with
  | empty => simpa
  | insert i t _ ih =>
    rw [Finset.set_biInter_insert, M.cut_inter (hs i) (hm t)]
    exact le_inf (h i) ih

end Cut

namespace Lim
variable [F.PP]
section
variable [PseudoMetrizableSpace α] [BorelSpace α]

lemma cut_open (h : l.Lim L M) {s} (hs : IsOpen s) :
    M.cut s ≤ l.cut (fun i ↦ (L i).cut s) := by
  obtain ⟨t, he, ht⟩ := ContinuitySet.exists_iUnion M.law hs
  conv_lhs => rw [he]
  refine M.cut_iUnion_le (fun n ↦ (ht n).measurableSet) fun n ↦ ?_
  rw [← (h.cut (ht n)).eq]
  exact l.cut_mono (Eventually.of_forall fun i ↦
    (L i).cut_mono hs.measurableSet ((subset_iUnion _ n).trans he.ge))

lemma cut_closed (h : l.Lim L M) {s} (hs : IsClosed s) :
    l.cut (fun i ↦ (L i).cut s) ≤ M.cut s := by
  obtain rfl := h.tgt
  obtain ⟨t, he, ht⟩ := ContinuitySet.exists_iInter M.law hs
  conv_rhs => rw [he]
  refine M.le_cut_iInter (fun n ↦ (ht n).measurableSet) (l.cut_le_full _) fun n ↦ ?_
  rw [← (h.cut (ht n)).eq]
  exact l.cut_mono (Eventually.of_forall fun i ↦
    (L i).cut_mono (ht n).measurableSet (he.le.trans (iInter_subset _ n)))

end

omit [TopologicalSpace α] in
private lemma projAux (hx : ∀ᶠ i in U, l.src i = X i) (hy : l.tgt = Y)
    (s) (hs : MeasurableSet s)
    (hc : (M.cut s ≤ l.cut (fun i ↦ (L i).cut s) ∧
        M.cut sᶜ ≤ l.cut (fun i ↦ (L i).cut sᶜ)) ∨
      (l.cut (fun i ↦ (L i).cut s) ≤ M.cut s ∧
        l.cut (fun i ↦ (L i).cut sᶜ) ≤ M.cut sᶜ)) :
    l.Arr l (fun i ↦ (L i).proj s) (M.proj s) := by
  subst Y
  let p := l.arr l (fun i ↦ (L i).proj s)
  have ha : l.Arr l (fun i ↦ (L i).proj s) p :=
    l.arr_self l (hx.mono fun i hi ↦ by rw [hi]; exact (L i).on_proj s)
  have hp : p.Proj l.tgt :=
    ⟨ha.on, ((ha.comp ha).congr (Eventually.of_forall fun i ↦ ((L i).isProj s).idem)).unique ha⟩
  have him : l.cut (fun i ↦ (L i).cut s) = p.im := ha.im.eq
  have hk := ha.ker.eq
  simp_rw [Label.ker_proj _ hs] at hk
  rw [him, hk, ← M.ker_proj hs] at hc
  have eq : p = M.proj s :=
    hc.elim (fun h ↦ hp.uniq (M.isProj _) h.1 h.2)
      (fun h ↦ ((M.isProj _).uniq hp h.1 h.2).symm)
  exact eq ▸ ha

lemma of_cut_le (hx : ∀ᶠ i in U, l.src i = X i) (hy : l.tgt = Y)
    (h : ∀ s, ContinuitySet M.law s → M.cut s ≤ l.cut (fun i ↦ (L i).cut s)) : l.Lim L M :=
  mk' fun s hs ↦ projAux hx hy s hs.measurableSet (.inl ⟨h _ hs,h _ hs.compl⟩)

lemma of_le_cut (hx : ∀ᶠ i in U, l.src i = X i) (hy : l.tgt = Y)
    (h : ∀ s, ContinuitySet M.law s → l.cut (fun i ↦ (L i).cut s) ≤ M.cut s) : l.Lim L M :=
  mk' fun s hs ↦ projAux hx hy s hs.measurableSet (.inr ⟨h _ hs,h _ hs.compl⟩)

variable [OpensMeasurableSpace α]

lemma of_cut_open (hx : ∀ᶠ i in U, l.src i = X i) (hy : l.tgt = Y)
    (h : ∀ s, IsOpen s → M.cut s ≤ l.cut (fun i ↦ (L i).cut s)) : l.Lim L M := by
  refine of_cut_le hx hy fun s hs ↦ ?_
  rw [← (M.cut_eq_iff isOpen_interior.measurableSet hs.measurableSet).mpr
    (interior_ae_eq_of_null_frontier hs.null)]
  exact (h _ isOpen_interior).trans (l.cut_mono (Eventually.of_forall fun i ↦
    (L i).cut_mono hs.measurableSet interior_subset))

lemma of_cut_closed (hx : ∀ᶠ i in U, l.src i = X i) (hy : l.tgt = Y)
    (h : ∀ s, IsClosed s → l.cut (fun i ↦ (L i).cut s) ≤ M.cut s) : l.Lim L M := by
  refine of_le_cut hx hy fun s hs ↦ ?_
  rw [← (M.cut_eq_iff isClosed_closure.measurableSet hs.measurableSet).mpr
    (closure_ae_eq_of_null_frontier hs.null)]
  exact (l.cut_mono (Eventually.of_forall fun i ↦
      (L i).cut_mono isClosed_closure.measurableSet subset_closure)).trans
    (h _ isClosed_closure)

end Lim
end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
