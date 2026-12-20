module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Word
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Constant

/-!
# Strict word families: API

* `F.tag r` colors a pen by a single color.
* `StrictOn.supp` computes supports from singleton supports.
* `StrictOn.sound` propagates soundness from singletons.
* `WordInput.word_supp`, `.word_sound`, `.word_idem`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet

variable {T : Tower} {C : Sheet} [C.Tensor] {F G H : Pen T C} {V : C.Ob → Prop}

/-! ## Coloring -/

section
variable [C.Tag] {c d : Set ℝ}

theorem Colors.mono (hf : F.Colors c) (h : c ⊆ d) : F.Colors d :=
  fun _ hu => (hf hu).mono h

theorem Colors.apart (hf : F.Colors c) (hg : G.Colors d) (hd : Disjoint c d) :
    F.Apart G :=
  fun _ _ hu hv => (hf hu).apart (hg hv) hd

theorem IsOne.colors [C.Linear KB] (h : F.IsOne) (c : Set ℝ) : F.Colors c := by
  intro u hu
  rw [h.dom, Set.mem_singleton_iff] at hu
  rw [hu,h.obj]
  exact .one _

/-- Decorate a pen by a color. -/
def tag (F : Pen T C) (r : ℝ) : Pen T C :=
  F.relabelTo (fun u => (F.obj u).tag r) (fun u => (F.obj u).enter r)

variable (F) (r : ℝ)

@[simp] theorem tag_supp : (F.tag r).supp = F.supp := rfl
@[simp] theorem tag_dom : (F.tag r).dom = F.dom := rfl
@[simp] theorem tag_obj (u) : (F.tag r).obj u = (F.obj u).tag r := rfl
theorem tag_map (u v s) :
    (F.tag r).map u v s = (F.obj v).enter r ⊚ F.map u v s ⊚ ((F.obj u).enter r).inv :=
  F.relabelTo_map (Ob.tgt_enter ..) (Ob.tgt_enter ..) _

theorem isoOn_tag (D) : F.IsoOn (F.tag r) (fun u => (F.obj u).enter r) D :=
  F.isoOn_relabelTo (fun _ _ => Ob.enter_on ..) (fun _ _ => Ob.iso_enter ..)

theorem iso_tag : F.Iso (F.tag r) (fun u => (F.obj u).enter r) :=
  F.isoOn_tag r _

theorem colors_tag : (F.tag r).Colors {r} :=
  fun _ _ => .tag _ rfl

variable {F}

variable [T.BasicLaws]

theorem Act.tag (h : F.Act) : (F.tag r).Act :=
  (F.isoOn_tag r _).symm.act_congr h rfl rfl

theorem Lex.tag (h : F.Lex) : (F.tag r).Lex :=
  (F.isoOn_tag r _).symm.lex_congr h rfl rfl

theorem Ex.tag (h : F.Ex) : (F.tag r).Ex :=
  (F.isoOn_tag r _).symm.ex_congr h rfl rfl

omit [T.BasicLaws] in
theorem All.tag (h : F.All V) (hv : KClosed V) : (F.tag r).All V := by
  intro u hu
  rw [tag_obj, ← Ob.tgt_enter]
  apply hv.iso (Ob.iso_enter ..)
  rw [Ob.src_enter]
  exact h hu

variable [C.Linear KB]

theorem Linear.tag (h : F.Linear) : (F.tag r).Linear :=
  (F.isoOn_tag r _).symm.linear h Set.Subset.rfl

theorem Fine.tag (h : F.Fine) : (F.tag r).Fine :=
  ⟨h.ex.tag r, h.linear.tag r, h.nonempty⟩

theorem Sound.tag (h : F.Sound V) (hv : KClosed V) : (F.tag r).Sound V :=
  ⟨h.fine.tag r, h.all.tag r hv⟩

end

/-! ## Soundness -/

variable [C.Linear KB]

namespace WordClosed

theorem ready (hv : WordClosed V) (hf : F.Sound V) (hg : G.Sound V)
    (hd : Disjoint F.supp G.supp) : F.Ready G :=
  .of_flat hd hf.lex hg.lex hf.linear hg.linear
    (fun _ hu => hv.flat (hf.all hu)) (fun _ hu => hv.flat (hg.all hu))

theorem sound_one (hv : WordClosed V) (h : F.IsOne) : F.Sound V := by
  refine ⟨⟨h.toEx,h.toLinear,by rw [h.dom]; exact Set.singleton_nonempty _⟩,?_⟩
  intro u hu
  rw [h.dom, Set.mem_singleton_iff] at hu
  rw [hu,h.obj]
  exact hv.one

theorem sound [T.Laws] [Laws] (hv : WordClosed V)
    (hf : F.Sound V) (hg : G.Sound V)
    (j : H.Joint F G) (hh : H.Ex) (lh : H.Linear) :
    H.Sound V :=
  ⟨⟨hh, lh, j.nonempty hf.nonempty hg.nonempty⟩,
    j.all hh.toLex hf.board.cofinal hg.board.cofinal hv.toKClosed
      (fun _ hu _ hv' => hv.mul (hf.all hu) (hg.all hv'))⟩

theorem prod [T.Laws] [Laws] [C.Reg] [C.Compatible KB]
    (hv : WordClosed V) (hf : F.Sound V) (hg : G.Sound V)
    (hd : Disjoint F.supp G.supp) : (F.prod G).Sound V :=
  let h := hv.ready hf hg hd
  hv.sound hf hg h.product.toJoint (h.ex hf.ex hg.ex) h.linear

end WordClosed

/-! ## Input monotonicity -/

variable [C.Tag] {ι : Type} {P Q : Finset ι → Pen T C} {color : ι → Set ℝ}
variable {S a b : Finset ι} {i : ι}

namespace WordInput

theorem sound (h : WordInput P color S V) (hi : i ∈ S) : (P {i}).Sound V :=
  ⟨⟨h.ex hi, h.linear hi, h.nonempty hi⟩, h.valued hi⟩

theorem mono (h : WordInput P color S V) (ha : a ⊆ S) :
    WordInput P color a V :=
  ⟨h.closed,h.unit,fun hi => h.ex (ha hi), fun hi => h.linear (ha hi),
    fun hi => h.valued (ha hi), fun hi => h.nonempty (ha hi),
    fun hi => h.colors (ha hi), fun hi => h.ink (ha hi),
    fun hi hj => h.disjoint (ha hi) (ha hj), fun hi hj => h.separate (ha hi) (ha hj)⟩

theorem congr (h : WordInput P color S V) (e : Q ∅ = P ∅) (s : ∀ i ∈ S, Q {i} = P {i}) :
    WordInput Q color S V where
  closed := h.closed
  unit := e.symm ▸ h.unit
  ex hi := s _ hi ▸ h.ex hi
  linear hi := s _ hi ▸ h.linear hi
  valued hi := s _ hi ▸ h.valued hi
  nonempty hi := s _ hi ▸ h.nonempty hi
  colors hi := s _ hi ▸ h.colors hi
  ink := h.ink
  disjoint hi hj := by rw [s _ hi,s _ hj]; exact h.disjoint hi hj
  separate := h.separate

theorem disjoint_biUnion (h : WordInput P color S V) (ha : a ⊆ S) (hb : b ⊆ S)
    (hd : Disjoint a b) :
    Disjoint (a.biUnion fun i => (P {i}).supp) (b.biUnion fun i => (P {i}).supp) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j,hj,hx'⟩ := Finset.mem_biUnion.mp hx'
  exact Finset.disjoint_left.mp (h.disjoint (ha hi) (hb hj) (Finset.disjoint_iff_ne.mp hd _ hi _ hj)) hx hx'

theorem separate_iUnion (h : WordInput P color S V) (ha : a ⊆ S) (hb : b ⊆ S)
    (hd : Disjoint a b) :
    Disjoint (⋃ i ∈ a, color i) (⋃ i ∈ b, color i) :=
  Set.disjoint_iUnion_left.mpr fun _ => Set.disjoint_iUnion_left.mpr fun hi =>
    Set.disjoint_iUnion_right.mpr fun _ => Set.disjoint_iUnion_right.mpr fun hj =>
      h.separate (ha hi) (hb hj) (Finset.disjoint_iff_ne.mp hd _ hi _ hj)

theorem inter_biUnion [DecidableEq ι] (h : WordInput P color S V)
    (ha : a ⊆ S) (hb : b ⊆ S) :
    ((a ∩ b).biUnion fun i => (P {i}).supp) =
      (a.biUnion fun i => (P {i}).supp) ∩ (b.biUnion fun i => (P {i}).supp) := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · rintro ⟨i,⟨hi,hi'⟩,hx⟩; exact ⟨⟨i,hi,hx⟩,⟨i,hi',hx⟩⟩
  · rintro ⟨⟨i,hi,hx⟩,⟨j,hj,hx'⟩⟩
    have : i = j := by
      by_contra ne
      exact Finset.disjoint_left.mp (h.disjoint (ha hi) (hb hj) ne) hx hx'
    subst j; exact ⟨i,⟨hi,hj⟩,hx⟩

end WordInput

/-! ## Strict systems -/

variable [DecidableEq ι]

namespace StrictOn

theorem mono (h : StrictOn P color S) (ha : a ⊆ S) : StrictOn P color a :=
  ⟨h.unit, fun hb => h.ex (hb.trans ha), fun hb => h.linear (hb.trans ha),
    fun hb => h.colors (hb.trans ha), fun hb hc => h.product (hb.trans ha) (hc.trans ha)⟩

theorem congr (h : StrictOn P color S) (e : ∀ a ⊆ S, Q a = P a) :
    StrictOn Q color S where
  unit := by rw [e ∅ (Finset.empty_subset _)]; exact h.unit
  ex ha := by rw [e _ ha]; exact h.ex ha
  linear ha := by rw [e _ ha]; exact h.linear ha
  colors ha := by rw [e _ ha]; exact h.colors ha
  product ha hb hd := by
    rw [e _ (Finset.union_subset ha hb), e _ ha, e _ hb]
    exact h.product ha hb hd

theorem induction (h : StrictOn P color S) (M : Finset ι → Pen T C → Prop)
    (empty : M ∅ (P ∅)) (singleton : ∀ i ∈ S, M {i} (P {i}))
    (mul : ∀ ⦃a b⦄, a ⊆ S → b ⊆ S → Disjoint a b → (P (a ∪ b)).Product (P a) (P b) →
      M a (P a) → M b (P b) → M (a ∪ b) (P (a ∪ b))) :
    ∀ ⦃a⦄, a ⊆ S → M a (P a) := by
  intro a ha
  induction a using Finset.induction_on with
  | empty => exact empty
  | @insert i b ni ih =>
      rw [Finset.insert_eq] at ha ⊢
      obtain ⟨hi,hb⟩ := Finset.union_subset_iff.mp ha
      have hd := Finset.disjoint_singleton_left.mpr ni
      exact mul hi hb hd (h.product hi hb hd) (singleton i (Finset.singleton_subset_iff.mp hi)) (ih hb)

theorem supp (h : StrictOn P color S) :
    ∀ ⦃a⦄, a ⊆ S → (P a).supp = a.biUnion fun i => (P {i}).supp :=
  h.induction (fun a F => F.supp = a.biUnion fun i => (P {i}).supp)
    (by simp [h.unit.supp]) (by simp)
    (fun _ _ _ _ _ p ha hb => by rw [p.supp, ha, hb, Finset.union_biUnion])

theorem sound [T.Laws] [Laws] (h : StrictOn P color S) (hi : WordInput P color S V) :
    ∀ ⦃a⦄, a ⊆ S → (P a).Sound V :=
  h.induction (fun _ F => F.Sound V) (hi.closed.sound_one h.unit)
    (fun _ => hi.sound)
    (fun _ _ ha hb _ p sa sb => hi.closed.sound sa sb p.toJoint
      (h.ex (Finset.union_subset ha hb)) (h.linear (Finset.union_subset ha hb)))

end StrictOn

/-! ## Criterion ignoring products by units -/

theorem StrictOn.of_nonempty [T.BasicLaws] [C.Compatible KB]
    (u : (P ∅).IsOne)
    (laws : ∀ a ⊆ S, a.Nonempty →
      (P a).Ex ∧ (P a).Linear ∧ (P a).Colors (⋃ i ∈ a, color i))
    (prod : ∀ ⦃a b⦄, a ⊆ S → b ⊆ S → Disjoint a b → a.Nonempty → b.Nonempty →
      (P (a ∪ b)).Product (P a) (P b)) :
    StrictOn P color S := by
  have h (a) (ha : a ⊆ S) :
      (P a).Ex ∧ (P a).Linear ∧ (P a).Colors (⋃ i ∈ a, color i) := by
    rcases a.eq_empty_or_nonempty with rfl|n
    · exact ⟨u.toEx, u.toLinear, u.colors _⟩
    · exact laws a ha n
  refine ⟨u, fun ha => (h _ ha).1, fun ha => (h _ ha).2.1, fun ha => (h _ ha).2.2, ?_⟩
  intro a b ha hb hd
  rcases a.eq_empty_or_nonempty with rfl|na
  · rw [Finset.empty_union]
    exact u.product_left (h b hb).1.toLex (h b hb).2.1
  rcases b.eq_empty_or_nonempty with rfl|nb
  · rw [Finset.union_empty]
    exact u.product_right (h a ha).1.toLex (h a ha).2.1
  exact prod ha hb hd na nb

theorem StrictOn.congr_nonempty [T.BasicLaws] [C.Compatible KB]
    (h : StrictOn P color S) (u : (Q ∅).IsOne)
    (e : ∀ a ⊆ S, a.Nonempty → Q a = P a) :
    StrictOn Q color S := by
  refine .of_nonempty u ?_ ?_
  · intro a ha na
    rw [e a ha na]
    exact ⟨h.ex ha, h.linear ha, h.colors ha⟩
  · intro a b ha hb hd na nb
    rw [e _ (Finset.union_subset ha hb) (na.mono Finset.subset_union_left), e a ha na, e b hb nb]
    exact h.product ha hb hd

theorem WordInput.strict_small [T.BasicLaws] [C.Compatible KB]
    (h : WordInput P color S V) (hs : S.card ≤ 1) :
    StrictOn P color S := by
  refine .of_nonempty h.unit ?_ ?_
  · intro a ha na
    have : a.card = 1 := le_antisymm ((Finset.card_le_card ha).trans hs) (Finset.card_pos.mpr na)
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp this
    have hi := Finset.singleton_subset_iff.mp ha
    exact ⟨h.ex hi, h.linear hi, by simpa using h.colors hi⟩
  · intro a b ha hb hd na nb
    have e := Finset.card_union_of_disjoint hd
    have := Finset.card_pos.mpr na
    have := Finset.card_pos.mpr nb
    have := Finset.card_le_card (Finset.union_subset ha hb)
    omega

/-! ## Canonical word -/

namespace WordInput

variable [WordService] [T.Laws] [C.Reg] [C.Compatible KB]

theorem word_input (h : WordInput P color S V) : WordInput (word P color) color S V :=
  h.congr (word_empty ..) (fun _ _ => word_singleton ..)

theorem word_idem (h : WordInput P color S V) :
    word (word P color) color S = word P color S :=
  h.word_input.word_fixed h.word_strict

theorem word_supp (h : WordInput P color S V) :
    (word P color S).supp = S.biUnion fun i => (P {i}).supp := by
  simpa only [word_singleton] using h.word_strict.supp Finset.Subset.rfl

theorem word_sound (h : WordInput P color S V) :
    (word P color S).Sound V :=
  ⟨⟨h.word_strict.ex Finset.Subset.rfl,h.word_strict.linear Finset.Subset.rfl,
      h.word_nonempty⟩, h.word_valued⟩

end WordInput

end OAI.NumberTheory.BSD.RADCOM.Pen
