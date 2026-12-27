module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import Mathlib.CategoryTheory.Abelian.Refinements


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology

namespace Guard

open _root_.CategoryTheory CategoryTheory Limits Preadditive

variable {ι : Type} {a b : Set ι} {S T : Set (Set ι)}

private def bit (a : Set ι) : ι → ℤ := a.indicator 1

/-- The indicator of a is an integral linear combination of indicators from S. -/
def Spans (S : Set (Set ι)) (a : Set ι) : Prop :=
  a.indicator (1 : ι → ℤ) ∈ AddSubgroup.closure ((fun d : Set ι => d.indicator 1) '' S)

namespace Spans

lemma mono (h : Spans S a) (hsub : S ⊆ T) : Spans T a :=
  AddSubgroup.closure_mono (image_mono hsub) h

lemma mem (ha : a ∈ S) : Spans S a := AddSubgroup.subset_closure ⟨_,ha,rfl⟩

lemma empty : Spans S ∅ := by rw [Spans, indicator_empty']; exact AddSubgroup.zero_mem _

lemma union (ha : Spans S a) (hb : Spans S b) (hd : Disjoint a b) : Spans S (a ∪ b) := by
  unfold Spans
  rw [Set.indicator_union_of_disjoint hd]
  exact AddSubgroup.add_mem _ ha hb

lemma compl (ha : Spans S a) (h : Spans S univ) : Spans S aᶜ := by
  have e := Set.indicator_union_of_disjoint (disjoint_compl_left (a := a)) (1 : ι → ℤ)
  rw [compl_union_self] at e
  have eq : aᶜ.indicator (1 : ι → ℤ) = univ.indicator 1 - a.indicator 1 :=
    (sub_eq_of_eq_add e).symm
  rw [Spans,eq]
  exact AddSubgroup.sub_mem _ h ha

universe v u

variable [Finite ι] {C : Type u} [Category.{v} C] [Abelian C] {E : C}
variable (K : Set ι → Subobject E)

private def coord (n : ι → ℤ) : E ⟶ ∏ᶜ fun i => (K {i}).quot :=
  Pi.lift (fun i => n i • (K {i}).proj)

private lemma coord_pi (n : ι → ℤ) (i) :
    coord K n ≫ Pi.π _ i = n i • (K {i}).proj := Pi.lift_comp_π _ _

private def affordable (H : Subobject E) : AddSubgroup (ι → ℤ) where
  carrier := {n | H.MapsTo (coord K n) (imageSubobject (coord K 1))}
  zero_mem' := by
    have : coord K 0 = 0 := by ext; simp [coord_pi]
    simp only [_root_.Set.mem_ofPred_eq,this]
    exact .zero ..
  add_mem' := by
    intro m n hm hn
    have : coord K (m+n) = coord K m + coord K n := by ext; simp [coord_pi, add_smul]
    rw [_root_.Set.mem_ofPred_eq,this]
    exact .add hm hn
  neg_mem' := by
    intro n hn
    have : coord K (-n) = -coord K n := by ext; simp [coord_pi]
    rw [_root_.Set.mem_ofPred_eq,this]
    exact .neg hn

variable (meet : ∀ a b, Disjoint a b → K (a ∪ b) = K a ⊓ K b)
include meet

omit [Finite ι] in
private lemma cond {i} (hi : i ∈ a) : (K a).arrow ≫ (K {i}).proj = 0 := by
  have e := meet {i} (a \ {i}) disjoint_sdiff_self_right
  rw [union_sdiff_cancel (singleton_subset_iff.mpr hi)] at e
  have h := (Subobject.MapsTo.of_le (e.le.trans inf_le_left)).condition
  rwa [Category.id_comp] at h

private lemma forward {H : Subobject E} (h : H ≤ K a ⊔ K aᶜ) :
    bit a ∈ affordable K H := by
  have left : (K a).arrow ≫ coord K (bit a) = 0 := by
    ext i
    by_cases hi : i ∈ a
    · simpa [coord_pi, bit, hi] using cond K meet hi
    · simp [coord_pi, bit, hi]
  have right : (K aᶜ).arrow ≫ coord K (bit a) = (K aᶜ).arrow ≫ coord K 1 := by
    ext i
    by_cases hi : i ∈ a
    · simp [coord_pi, bit, hi]
    · simpa [coord_pi, bit, hi] using (cond K meet (show i ∈ aᶜ from hi)).symm
  change H.MapsTo (coord K (bit a)) (imageSubobject (coord K 1))
  refine Subobject.MapsTo.mono_left ?_ h
  rw [Subobject.MapsTo.sup_left_iff]
  constructor
  · rw [Subobject.mapsTo_iff_zero, ← Category.assoc,left,zero_comp]
  · rw [Subobject.mapsTo_iff_zero, ← Category.assoc,right,Category.assoc,
      ← Subobject.mapsTo_iff_zero]
    exact Subobject.push_le_image _ _

private lemma into {X} (f : X ⟶ E) (ha : a.Nonempty)
    (h : ∀ i ∈ a, f ≫ (K {i}).proj = 0) : imageSubobject f ≤ K a := by
  induction a, a.toFinite using Set.Finite.induction_on with
  | empty => cases ha; contradiction
  | @insert i a hi _ ih =>
    have s := Subobject.image_le_kernel_iff.mpr (h i (mem_insert ..))
    rw [← Subobject.pull_bot, Subobject.pull_proj_bot] at s
    rcases a.eq_empty_or_nonempty with rfl|hn
    · simpa using s
    · rw [← singleton_union, meet _ _ (disjoint_singleton_left.mpr hi)]
      exact le_inf s (ih hn (fun _ hj => h _ (.inr hj)))

private lemma backward {H : Subobject E} (base : H ≤ K ∅)
    (h : bit a ∈ affordable K H) : H ≤ K a ⊔ K aᶜ := by
  rcases a.eq_empty_or_nonempty with rfl | ha
  · exact base.trans le_sup_left
  rcases aᶜ.eq_empty_or_nonempty with e | hac
  · rw [e]; exact base.trans le_sup_right
  change H.MapsTo (coord K (bit a)) (imageSubobject (coord K 1)) at h
  obtain ⟨X,p,_,x,eq⟩ := surjective_up_to_refinements_of_epi
    (factorThruImageSubobject (coord K 1)) h.restrict
  let y := p ≫ H.arrow
  have e : y ≫ coord K (bit a) = x ≫ coord K 1 := by
    simpa [y] using congrArg (· ≫ (imageSubobject (coord K 1)).arrow) eq
  have ei i := congrArg (· ≫ Pi.π _ i) e
  have ix : imageSubobject x ≤ K aᶜ := into K meet _ hac (fun i hi => by
    simpa [coord_pi,bit,show i ∉ a from hi] using (ei i).symm)
  have iy : imageSubobject (y-x) ≤ K a := into K meet _ ha (fun i hi => by
    rw [sub_comp,sub_eq_zero]
    simpa [coord_pi,bit,hi] using ei i)
  have cancel : ((⊤ : Subobject X).push (y-x+x)) = H := by
    rw [sub_add_cancel]
    unfold y
    rw [Subobject.push_comp, Subobject.push_top, Subobject.image_eq_top_iff.mpr inferInstance,
      Subobject.push_arrow_top]
  refine cancel.ge.trans ((Subobject.push_add_le ..).trans ?_)
  rw [Subobject.push_top,Subobject.push_top]
  exact sup_le_sup iy ix

/-- Mask projection lemma. -/
lemma project (h : Spans S a) {H : Subobject E} (base : H ≤ K ∅)
    (gen : ∀ b ∈ S, H ≤ K b ⊔ K bᶜ) : H ≤ K a ⊔ K aᶜ := by
  have : AddSubgroup.closure (bit '' S) ≤ affordable K H :=
    (AddSubgroup.closure_le _).mpr (by rintro _ ⟨b,hb,rfl⟩; exact forward K meet (gen _ hb))
  exact backward K meet base (this h)

end Spans

-- Laminar generation via π-λ.

section Laminar

open scoped Classical

variable [Finite ι]

def Laminar (L : Set (Set ι)) : Prop :=
  ∀ ⦃a⦄, a ∈ L → ∀ ⦃b⦄, b ∈ L → (a ∩ b).Nonempty → a ⊆ b ∨ b ⊆ a

private lemma dynkin_iUnion {D : Set ι → Prop} (hem : D ∅)
    (hu : ∀ a b, Disjoint a b → D a → D b → D (a ∪ b)) {f : ℕ → Set ι}
    (hd : Pairwise (fun i j => Disjoint (f i) (f j))) (hf : ∀ i, D (f i)) :
    D (⋃ i, f i) := by
  rw [← sUnion_range]
  suffices ∀ S ⊆ range f, D (⋃₀ S) from this _ Subset.rfl
  intro S
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty => simpa using hem
  | @insert i S hi _ ih =>
    intro h
    obtain ⟨j,rfl⟩ := h (mem_insert i S)
    have hS : S ⊆ range f := (subset_insert _ _).trans h
    rw [sUnion_insert]
    refine hu _ _ ?_ (hf j) (ih hS)
    refine disjoint_left.mpr ?_
    rintro x hx ⟨y,hy,hxy⟩
    obtain ⟨k,rfl⟩ := hS hy
    exact disjoint_left.mp (hd (show j ≠ k by rintro rfl; contradiction)) hx hxy

private lemma laminar_dynkin {red : Set ι} {L : Set (Set ι)}
    (hl : Laminar L)
    (hs : ∀ i ∈ red, ∀ j ∉ red, ∃ a ∈ L, i ∈ a ↔ j ∉ a)
    {D : Set ι → Prop} (hd : ∀ a ∈ L, D a) (hem : D ∅) (hc : ∀ a, D a → D aᶜ)
    (hu : ∀ a b, Disjoint a b → D a → D b → D (a ∪ b)) : D red := by
  have hπ : IsPiSystem L := by
    intro a ha b hb h
    rcases hl ha hb h with h|h
    · rwa [inter_eq_self_of_subset_left h]
    · rwa [inter_eq_self_of_subset_right h]
  let : MeasurableSpace ι := MeasurableSpace.generateFrom L
  refine MeasurableSpace.induction_on_inter (C := fun a _ => D a) rfl hπ hem hd
    (fun a _ => hc a) (fun _ h _ => dynkin_iUnion hem hu h) red ?_
  have H (i : red) (j : ↥(redᶜ)) : ∃ a, MeasurableSet a ∧ i.val ∈ a ∧ j.val ∉ a := by
    obtain ⟨a,h,e⟩ := hs i i.property j j.property
    have hm : MeasurableSet a := MeasurableSpace.measurableSet_generateFrom h
    by_cases hi : i.val ∈ a
    · exact ⟨a, hm, hi, e.mp hi⟩
    · exact ⟨aᶜ, hm.compl, hi, mt e.mpr hi⟩
  choose a ha hi hj using H
  have e : red = ⋃ i, ⋂ j, a i j := by
    ext x
    simp only [mem_iUnion, mem_iInter]
    constructor
    · intro hx
      exact ⟨⟨x,hx⟩, hi _⟩
    · rintro ⟨i,hx⟩
      exact of_not_not fun hr => hj i ⟨x,hr⟩ (hx _)
  rw [e]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iInter (ha i)

end Laminar

lemma Laminar.spans [Finite ι] {L : Set (Set ι)} (hl : Laminar L)
    (hu : univ ∈ S)
    (hs : ∀ i ∈ a, ∀ j ∉ a, ∃ d ∈ L, (i ∈ d ↔ j ∉ d) ∧ d ∈ S) : Spans S a := by
  refine laminar_dynkin (D := Spans S) (L := L ∩ S) (fun _ ha _ hb => hl ha.1 hb.1) ?_
    (fun _ ha => .mem ha.2) .empty (fun _ ha => ha.compl (.mem hu)) (fun _ _ hd ha hb => ha.union hb hd)
  intro i hi j hj
  obtain ⟨d,hd,e,good⟩ := hs i hi j hj
  exact ⟨d,⟨hd,good⟩,e⟩

lemma spans_fiberwise [Finite ι] {κ : Type*} (f : ι → κ)
    (hu : univ ∈ S) (hf : ∀ k, {i | f i = k} ∈ S)
    (hs : ∀ k, ∃ L : Set (Set ι), Laminar L ∧
      ∀ i ∈ a, f i = k → ∀ j ∉ a, f j = k →
        ∃ d ∈ L, d ⊆ {i | f i = k} ∧ (i ∈ d ↔ j ∉ d) ∧ d ∈ S) : Spans S a := by
  choose L hl h using hs
  let v k := {i | f i = k}
  refine Laminar.spans (L := {d | ∃ k, d ⊆ v k ∧ (d = v k ∨ d ∈ L k)}) ?_ hu ?_
  · rintro c ⟨k,hc,hcl⟩ d ⟨k',hd,hdl⟩ ⟨i,hi,hi'⟩
    have e : k = k' := (show f i = k from hc hi).symm.trans (hd hi')
    subst k'
    rcases hcl with rfl|hcl
    · exact .inr hd
    rcases hdl with rfl|hdl
    · exact .inl hc
    exact hl k hcl hdl ⟨i,hi,hi'⟩
  · intro i hi j hj
    by_cases e : f j = f i
    · obtain ⟨d,hd,sub,sep,good⟩ := h (f i) i hi rfl j hj e
      exact ⟨d, ⟨f i,sub,.inr hd⟩,sep,good⟩
    · exact ⟨v (f i),⟨f i,Subset.rfl,.inl rfl⟩,iff_of_true rfl e,hf _⟩

/-- A horizontal input in the decomposition. -/
structure Input (F : Level) (P : Rx) : Prop where
  nonneg : 0 ≤ P
  pin : P.x.IsPin
  y : P.y = 0
  smooth : P.seam.Smooth
  compact : P.seam.Compact
  level : P.AtLevel F

def AllSplits (F : Level) (A B : Rx) (U : Pole) : Prop :=
  ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β = 1 ∧
    ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 →
      GuardsAt F ((s/α) • A) ((t/β) • B) U

structure Mark (F : Level) (ink : Set ι → Rx) : Prop where
  input (a : Set ι) : Input F (ink a)
  apart (a b : Set ι) : Disjoint a b → ink a ⊓ ink b = 0
  union (a b : Set ι) : Disjoint a b → ink (a ∪ b) = ink a + ink b

/-- Spread the prescriptions on an alphabet of smooth pieces; the mask is
generated by masks satisfying r. -/
def Marked (F : Level) (r : Rx → Rx → Prop) (P Q : Rx) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (ink : Set ι → Rx) (a : Set ι), Mark F ink ∧
    P = ink a ∧ Q = ink aᶜ ∧ Spans {b | r (ink b) (ink bᶜ)} a

variable {F : Level} {ink : Set ι → Rx}

lemma Mark.empty (h : Mark F ink) : ink ∅ = 0 := by
  simpa using h.apart ∅ ∅ (by simp)

lemma Mark.total (h : Mark F ink) (a : Set ι) : ink a + ink aᶜ = ink univ := by
  rw [← h.union _ _ disjoint_compl_right,union_compl_self]

end Guard
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
