module
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Lim
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Tensor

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
variable {β : Type*} [TopologicalSpace β] [MeasurableSpace β]

lemma of_open_basis [OpensMeasurableSpace α] [SecondCountableTopology α] [F.PP]
    (hx : ∀ᶠ i in U, l.src i = X i) (hy : l.tgt = Y)
    (h : ∀ s, IsOpen s → ∀ x ∈ s, ∃ t, IsOpen t ∧ x ∈ t ∧ t ⊆ s ∧
      M.cut t ≤ l.cut (fun i ↦ (L i).cut t)) :
    l.Lim L M := by
  refine of_cut_open hx hy fun s hs ↦ ?_
  choose t ho hmem hsub hcut using (fun x : s ↦ h s hs x x.2)
  obtain ⟨I,hI,hbig⟩ := isOpen_iUnion_countable t ho
  have := hI.to_subtype
  have he : (⋃ x : I, t x) = s := by
    rw [iUnion_subtype, hbig]
    exact Subset.antisymm (iUnion_subset hsub) (fun x hx ↦
      mem_iUnion.mpr ⟨⟨x,hx⟩, hmem _⟩)
  conv_lhs => rw [← he]
  refine M.cut_iUnion_le (fun x : I ↦ (ho x).measurableSet) fun x ↦ ?_
  exact (hcut x).trans (l.cut_mono (Eventually.of_forall fun i ↦
    (L i).cut_mono hs.measurableSet (hsub x)))

section Pair
variable [BorelSpace α] [BorelSpace β]
variable {J : ∀ i, Label (X i).End (α × β)} {K : Label Y.End (α × β)}

omit [BorelSpace β] in
lemma fst (h : l.Lim J K) : l.Lim (fun i ↦ (J i).fst) K.fst :=
  h.map_ae measurable_fst (Eventually.of_forall fun _ ↦ continuous_fst.continuousAt)

omit [BorelSpace α] in
lemma snd (h : l.Lim J K) : l.Lim (fun i ↦ (J i).snd) K.snd :=
  h.map_ae measurable_snd (Eventually.of_forall fun _ ↦ continuous_snd.continuousAt)

variable [F.PP] [PseudoMetrizableSpace α] [PseudoMetrizableSpace β]
variable [SecondCountableTopology α] [SecondCountableTopology β]

lemma of_fst_snd (h : l.Lim (fun i ↦ (J i).fst) K.fst)
    (h' : l.Lim (fun i ↦ (J i).snd) K.snd) : l.Lim J K := by
  refine of_open_basis h.src h.tgt fun s hs x hx ↦ ?_
  obtain ⟨u,v,hu,hv,hxu,hxv,hsu⟩ := isOpen_prod_iff.mp hs x.1 x.2 hx
  refine ⟨_, hu.prod hv, ⟨hxu,hxv⟩,hsu,?_⟩
  simp_rw [Label.cut_prod _ hu.measurableSet hv.measurableSet]
  rw [cut_inf]
  exact inf_le_inf (h.cut_open hu) (h'.cut_open hv)

lemma pair_right [StandardBorelSpace α] [StandardBorelSpace β] [CompleteSpace Y.End]
    {N : Label Y.End β} (h : l.Lim (fun i ↦ (J i).fst) M)
    (h' : l.Lim (fun i ↦ (J i).snd) N) : l.Lim J (M.pair N) := by
  have hc := h.commutes h' (Eventually.of_forall fun i ↦ (J i).commutes_fst_snd)
  apply of_fst_snd
  · rwa [Label.fst_pair hc]
  · rwa [Label.snd_pair hc]

lemma pair [StandardBorelSpace α] [StandardBorelSpace β] [CompleteSpace Y.End]
    [∀ i, CompleteSpace (X i).End]
    {P : ∀ i, Label (X i).End β} {N : Label Y.End β}
    (h : l.Lim L M) (h' : l.Lim P N) (hc : ∀ᶠ i in U, (L i).Commutes (P i)) :
    l.Lim (fun i ↦ (L i).pair (P i)) (M.pair N) :=
  pair_right
    (h.congr (hc.mono fun _ hi ↦ .of_eq (Label.fst_pair hi).symm) (.refl _))
    (h'.congr (hc.mono fun _ hi ↦ .of_eq (Label.snd_pair hi).symm) (.refl _))

end Pair

section Pi

variable {κ : Type*} {A : κ → Type*} [∀ j, TopologicalSpace (A j)] [∀ j, MeasurableSpace (A j)]
variable [∀ j, BorelSpace (A j)]
variable {J : ∀ i, Label (X i).End (∀ j, A j)} {K : Label Y.End (∀ j, A j)}

lemma coord (h : l.Lim J K) (j) : l.Lim (fun i ↦ (J i).coord j) (K.coord j) :=
  h.map_ae (measurable_pi_apply j) (Eventually.of_forall fun _ ↦ (continuous_apply j).continuousAt)

variable [Countable κ] [∀ j, SecondCountableTopology (A j)] [∀ j, PseudoMetrizableSpace (A j)] [F.PP]

lemma of_coord (hx : ∀ᶠ i in U, l.src i = X i) (hy : l.tgt = Y)
    (h : ∀ j, l.Lim (fun i ↦ (J i).coord j) (K.coord j)) :
    l.Lim J K := by
  classical
  subst Y
  refine of_open_basis hx rfl fun s hs x hxs ↦ ?_
  obtain ⟨t,u,hu,hsub⟩ := isOpen_pi_iff.mp hs x hxs
  have hopen (t' : Finset κ) (ht : t' ⊆ t) : IsOpen ((t' : Set κ).pi u) :=
    isOpen_set_pi t'.finite_toSet fun j hj ↦ (hu j (ht hj)).1
  refine ⟨_, hopen t (by rfl), fun j hj ↦ (hu j hj).2, hsub, ?_⟩
  generalize hfix : t = t' -- avoid generalizing in hopen
  have ht : t' ⊆ t := hfix.ge
  clear hfix
  induction t' using Finset.induction_on with
  | empty =>
    have he := l.cut_congr (hx.mono fun i hi ↦ congrArg Ob.full hi)
    simpa using he.le
  | insert j r _ ih =>
    obtain ⟨hj,hr⟩ := Finset.insert_subset_iff.mp ht
    have e : ((↑(insert j r) : Set κ).pi u) =
        (fun x : ∀ j, A j ↦ x j) ⁻¹' u j ∩ (r : Set κ).pi u := by
      ext; simp [Set.mem_pi]
    simp_rw [e, Label.cut_inter _ (measurable_pi_apply j (hu j hj).1.measurableSet)
      (hopen r hr).measurableSet, ← Label.cut_map _ (measurable_pi_apply j)
      (hu j hj).1.measurableSet]
    rw [cut_inf]
    exact inf_le_inf ((h j).cut_open (hu j hj).1) (ih hr)

end Pi

lemma of_zero (hx : ∀ᶠ i in U, l.src i = X i) (hy : l.tgt = Y) (hz : Y.rk = 0) :
    l.Lim L M := by
  subst Y
  refine mk' fun s _ ↦ ⟨hx.mono fun i hi ↦ by rw [hi]; exact (L i).on_proj s, ?_⟩
  apply Arr.ext (by simp) (by simp)
  intro x
  have h (f : D.Arr) (hf : f.tgt = l.tgt) : f x = 0 := by
    have := f.apply_mem x
    rw [hf, Ob.rk_eq_zero.mp hz] at this
    exact this
  rw [h _ (by simp), h _ (by simp)]

section Tensor

variable [∀ i, (C i).Reg] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
variable [∀ i, (C i).ProductLength]
variable [D.Tensor] [D.Rectangle] [D.ProductLength] [F.Sym] [Nonempty α]

lemma tensorRight (h : l.Lim L M) (hx' : ∀ᶠ i in U, l'.src i = X' i) (hy' : l'.tgt = Y') :
    (l * l').Lim (fun i ↦ (L i).tensorRight (X' i)) (M.tensorRight Y') := by
  obtain rfl := h.tgt
  subst Y'
  rcases l'.tgt.rk_nonneg.eq_or_lt with he|he
  · exact of_zero ((h.src.and hx').mono fun i hi ↦ congrArg₂ (· * ·) hi.1 hi.2)
      rfl (by rw [Ob.rk_mul, ← he, mul_zero])
  · refine mk' fun s hs ↦ ?_
    have hz := hs.null
    rw [Label.law_tensorRight, Measure.smul_apply, smul_eq_mul] at hz
    simp_rw [Label.proj_tensorRight]
    exact (h.proj ⟨hs.measurableSet, (mul_eq_zero.mp hz).resolve_left
      (ENNReal.ofReal_pos.mpr he).ne'⟩).mul (Arr.id_of l' hx')

lemma tensorLeft (h : l.Lim L M) (hx' : ∀ᶠ i in U, l'.src i = X' i) (hy' : l'.tgt = Y') :
    (l' * l).Lim (fun i ↦ (L i).tensorLeft (X' i)) (M.tensorLeft Y') := by
  obtain rfl := h.tgt
  subst Y'
  rcases l'.tgt.rk_nonneg.eq_or_lt with he|he
  · exact of_zero ((hx'.and h.src).mono fun i hi ↦ congrArg₂ (· * ·) hi.1 hi.2)
      rfl (by rw [Ob.rk_mul, ← he, zero_mul])
  · refine mk' fun s hs ↦ ?_
    have hz := hs.null
    rw [Label.law_tensorLeft, Measure.smul_apply, smul_eq_mul] at hz
    simp_rw [Label.proj_tensorLeft]
    exact (Arr.id_of l' hx').mul (h.proj ⟨hs.measurableSet, (mul_eq_zero.mp hz).resolve_left
      (ENNReal.ofReal_pos.mpr he).ne'⟩)

lemma tensor [F.PP] [PseudoMetrizableSpace α] [BorelSpace α]
    [SecondCountableTopology α] [StandardBorelSpace α]
    [PseudoMetrizableSpace β] [BorelSpace β]
    [SecondCountableTopology β] [StandardBorelSpace β] [Nonempty β]
    [∀ i, CompleteSpace (X i * X' i).End] [CompleteSpace (Y * Y').End]
    {K : ∀ i, Label (X' i).End β} {N : Label Y'.End β}
    (h : l.Lim L M) (h' : l'.Lim K N) :
    (l * l').Lim (fun i ↦ (L i).tensor (K i)) (M.tensor N) :=
  (h.tensorRight h'.src h'.tgt).pair (h'.tensorLeft h.src h.tgt)
    (Eventually.of_forall fun i ↦ (L i).commutes_cylinders (K i))

end Tensor

section Transport

variable [F.PP] [PseudoMetrizableSpace α] [BorelSpace α] {f : ∀ i, (C i).Arr} {g : D.Arr}

/-- Passage to quotients, also isomorphism transport. -/
lemma of_epi (h : l.Lim L M) (hf : l.Arr l' f g)
    (ha : ∀ᶠ i in U, (L i).Intertwines (L' i) (f i))
    (ht : M.Intertwines M' g) (he : g.Epi) : l'.Lim L' M' := by
  refine of_cut_open ?_ (hf.tgt.symm.trans ht.on.tgt) fun s hs ↦ ?_
  · filter_upwards [ha,hf.host] with i hi hi'
    exact hi'.tgt.symm.trans hi.on.tgt
  · rw [← ht.map_cut_epi he]
    refine (g.map_mono (h.cut_open hs)).trans ?_
    rw [← hf.cut_map]
    exact l'.cut_mono (ha.mono fun _ hi ↦ by
      rw [hi.map_cut]
      exact inf_le_right)

/-- Passage to subobjects. -/
lemma of_mono (h' : l'.Lim L' M') (hf : l.Arr l' f g)
    (ha : ∀ᶠ i in U, (L i).Intertwines (L' i) (f i))
    (ht : M.Intertwines M' g) (hm : g.Mono) : l.Lim L M := by
  refine of_cut_closed ?_ (hf.src.symm.trans ht.on.src) fun s hs ↦ ?_
  · filter_upwards [ha,hf.host] with i hi hi'
    exact hi'.src.symm.trans hi.on.src
  · rw [← ht.comap_cut_mono hm]
    refine le_trans ?_ (g.comap_mono (h'.cut_closed hs))
    rw [← hf.cut_comap]
    exact l.cut_mono (ha.mono fun _ hi ↦ by
      rw [hi.comap_cut]
      exact le_sup_left)

end Transport
end Lim
end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
