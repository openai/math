module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Part


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal Pointwise

namespace BSD.Probe.Stone.Privacy
open RAb

universe u

variable {P : Probe.{u}} {B : P.Stone}
variable (S q : B.Privacy) {M N : Type u} [AddCommGroup M] [AddCommGroup N]
variable {U V : P.C}

theorem bot_cost_cls (x : B.L U M) :
    (⊥ : (q.W M).Part).cost (q.cls x) = q.price x := by
  simp [Part.cost, price]

section Classes

def classes (p : ∀ ⦃U⦄, B.L U M → Prop) : (q.W M).Part :=
  .localize (fun z => z = 0 ∨ ∃ x, p x ∧ q.cls x = z) (Or.inl rfl)

variable {p : ∀ ⦃U⦄, B.L U M → Prop}

theorem classes_apply' (z : q.W M U) :
    q.classes p z ↔ Loc (fun a => (q.W M).res a z = 0 ∨
      ∃ x, p x ∧ q.cls x = (q.W M).res a z) := .rfl

theorem classes_apply (hp : ∀ U, ∃ x : B.L U M, p x ∧ q.read x) (z : q.W M U) :
    q.classes p z ↔ Loc (fun a => ∃ x, p x ∧ q.cls x = (q.W M).res a z) := by
  rw [classes_apply']
  constructor
  · intro hz
    apply hz.mono
    rintro V a (h|h)
    · rw [h]
      simpa using hp V
    · exact h
  · exact fun hz => hz.mono fun _ => Or.inr

theorem cls_classes (stable : ∀ ⦃U V⦄ (a : V ⟶ U) ⦃x⦄, p x → p (B.pull a x))
    {x : B.L U M} (hx : p x) : q.classes p (q.cls x) :=
  Loc.pure fun a => Or.inr ⟨_, stable a hx, (q.res_cls a x).symm⟩

theorem classes_le {T : (q.W M).Part}
    (h : ∀ ⦃U⦄ (x : B.L U M), p x → T (q.cls x)) :
    q.classes p ≤ T := by
  intro U z hz
  apply T.of_loc
  apply ((q.classes_apply' z).mp hz).mono
  rintro V a (he|⟨x,hx,he⟩)
  · rw [he]; exact T.zero
  · rw [← he]; exact h x hx

theorem h_classes_le (T : (q.W M).Part) {r : ℝ≥0∞}
    (h : ∀ ⦃U⦄ (x : B.L U M), p x → T.cost (q.cls x) ≤ r) :
    Probe.h (q.classes p) T ≤ r := by
  refine iSup_le fun U => iSup_le fun z => iSup_le fun hz => ?_
  rw [← zero_add r, ← ((q.classes_apply' z).mp hz).cost_zero]
  apply cost_bind
  rintro V a (he|⟨x,hx,he⟩)
  · refine (cost_le (𝟙 _) ?_).trans (by simp)
    simp only [Category.id_comp, he]
    exact T.zero
  · simpa only [Part.cost, he, Pre.res_comp] using h x hx

theorem h_classes (stable : ∀ ⦃U V⦄ (a : V ⟶ U) ⦃x⦄, p x → p (B.pull a x)) :
    h (q.classes p) ⊥ = q.amount p := by
  apply le_antisymm
  · apply q.h_classes_le
    intro U x hx
    rw [bot_cost_cls]
    exact q.price_le_amount hx
  · refine q.amount_le fun U x hx => ?_
    rw [← q.bot_cost_cls x]
    exact le_iSup_of_le U (le_iSup_of_le (q.cls x) (le_iSup_of_le (q.cls_classes stable hx) le_rfl))

end Classes

/-- Image of `S`-readable labels valued in `A`, modulo `q`. -/
def box (A : Set M) : (q.W M).Part :=
  q.classes fun _ x => S.read x ∧ ∀ u, x u ∈ A

variable {S q} {T : B.Privacy} {A D : Set M}

theorem box_apply (hne : A.Nonempty) (z : q.W M U) :
    S.box q A z ↔ Loc (fun a => ∃ x, S.read x ∧ (∀ u, x u ∈ A) ∧
      q.cls x = (q.W M).res a z) := by
  rw [box, classes_apply]
  · simp only [and_assoc]
  · obtain ⟨x,hx⟩ := hne
    exact fun _ => ⟨.const _ x, ⟨S.read_const _,fun _ => hx⟩, q.read_const _⟩

theorem box_univ_apply (z : q.W M U) :
    S.box q Set.univ z ↔ Loc (fun a => ∃ x, S.read x ∧ q.cls x = (q.W M).res a z) := by
  simp [box_apply Set.univ_nonempty]

theorem cls_box (q : B.Privacy) {S : B.Privacy} {x : B.L U M} (hx : S.read x) (hxA : ∀ u, x u ∈ A) :
    S.box q A (q.cls x) :=
  q.cls_classes (fun _ _ a _ h => ⟨h.1.pull a,fun _ => h.2 _⟩) ⟨hx,hxA⟩

theorem cls_box_univ (q : B.Privacy) {S : B.Privacy} {x : B.L U M} (hx : S.read x) :
    S.box q Set.univ (q.cls x) :=
  q.cls_box hx (fun _ => Set.mem_univ _)

theorem box_le {C : (q.W M).Part}
    (h : ∀ ⦃U⦄ (x : B.L U M), S.read x → (∀ u, x u ∈ A) → C (q.cls x)) :
    S.box q A ≤ C :=
  q.classes_le fun _ x hx => h x hx.1 hx.2

theorem box_univ_le {C : (q.W M).Part}
    (h : ∀ ⦃U⦄ (x : B.L U M), S.read x → C (q.cls x)) :
    S.box q Set.univ ≤ C :=
  box_le fun _ x hx _ => h x hx

theorem box_mono (h : S ≤ T) (ha : A ⊆ D) : S.box q A ≤ T.box q D :=
  box_le fun _ _ hx hs => q.cls_box (hx.mono h) fun _ => ha (hs _)

theorem box_le_box_univ : S.box q A ≤ S.box q Set.univ :=
  box_mono le_rfl (Set.subset_univ _)

/-- The fundamental observation on label representatives. -/
theorem cls_box_univ_iff (h : q ≤ S) (x : B.L U M) :
    S.box q Set.univ (q.cls x) ↔ S.read x := by
  refine ⟨fun hx => S.read_local x ?_, q.cls_box_univ⟩
  rw [box_univ_apply] at hx
  apply hx.mono
  rintro V a ⟨y,hy,he⟩
  rw [res_cls, cls_eq_cls] at he
  simpa using hy.sub (he.mono h)

theorem read_of_cls_box (h : q ≤ S) {x : B.L U M} (hx : S.box q A (q.cls x)) :
    S.read x :=
  (cls_box_univ_iff h x).mp (box_le_box_univ hx)

theorem box_subsingleton (h : A.Subsingleton) : S.box q A = ⊥ :=
  bot_unique (box_le fun _ x _ hs =>
    (q.cls_eq_zero x).mpr (fun _ _ _ => h (hs _) (hs _)))

@[simp] theorem box_empty : S.box q (∅ : Set M) = ⊥ :=
  box_subsingleton Set.subsingleton_empty

@[simp] theorem box_singleton (a : M) : S.box q {a} = ⊥ :=
  box_subsingleton Set.subsingleton_singleton

@[simp] theorem box_top_univ :
    (⊤ : B.Privacy).box q (Set.univ : Set M) = ⊤ :=
  top_unique fun _ z _ => (box_univ_apply z).mpr ((q.loc_cls z).mono
    (fun _ ⟨x,hx⟩ => ⟨x,read_top x,hx⟩))

theorem box_of_le (h : S ≤ q) : S.box q A = ⊥ :=
  bot_unique (box_le fun _ x hx _ => (q.cls_eq_zero x).mpr (hx.mono h))

@[simp] theorem box_self : q.box q A = ⊥ := box_of_le le_rfl

theorem box_inf_le {C D : (q.W M).Part}
    (h : ∀ ⦃U⦄ (x : B.L U M), S.read x → (∀ u, x u ∈ A) →
      C (q.cls x) → D (q.cls x)) :
    S.box q A ⊓ C ≤ D := by
  intro U z hz
  apply D.of_loc
  apply ((q.classes_apply' z).mp hz.1).mono
  rintro V a (he|⟨x,⟨hx,hxa⟩,he⟩)
  · rw [he]; exact D.zero
  rw [← he]
  exact h x hx hxa (by rw [he]; exact C.res a hz.2)

theorem box_inf_univ (h : q ≤ T) :
    S.box q A ⊓ T.box q Set.univ = (S ⊓ T).box q A := by
  apply le_antisymm
  · exact box_inf_le fun _ x hx hxa hx' =>
      q.cls_box ((read_inf _ _ _).mpr ⟨hx,(cls_box_univ_iff h x).mp hx'⟩) hxa
  · exact le_inf (box_mono inf_le_left .rfl) (box_mono inf_le_right (Set.subset_univ _))

theorem box_inf (h : q ≤ T) :
    (S ⊓ T).box q A = S.box q A ⊓ T.box q A :=
  le_antisymm (le_inf (box_mono inf_le_left .rfl) (box_mono inf_le_right .rfl))
    (by rw [← box_inf_univ h]; exact inf_le_inf_left _ box_le_box_univ)

theorem box_eq_top_inf (h : q ≤ S) :
    S.box q A = (⊤ : B.Privacy).box q A ⊓ S.box q Set.univ := by
  rw [box_inf_univ h, top_inf_eq]


/-- Lift letters using any relation witnessing pointwise existence. -/
theorem read.lift {α β : Type*} {x : B.L U α}
    (hx : S.read x) (r : α → β → Prop) (h : ∀ u, ∃ b, r (x u) b) :
    ∃ y : B.L U β, S.read y ∧ ∀ u, r (x u) (y u) := by
  have : Nonempty β := (h Classical.ofNonempty).nonempty
  have hw : ∀ a ∈ Set.range x, ∃ b, r a b := by rintro _ ⟨u,rfl⟩; exact h u
  choose! f hf using hw
  exact ⟨x.map f,hx.map _,fun u => hf _ ⟨_,rfl⟩⟩

variable (S q)

theorem box_neg : S.box q (-A) = - S.box q A := by
  apply le_antisymm
  · refine box_le fun _ x hx hs => ?_
    rw [Part.neg_apply, ← map_neg]
    exact q.cls_box hx.neg hs
  · have : S.box q A ≤ - S.box q (-A) := by
      refine box_le fun _ x hx hs => ?_
      rw [Part.neg_apply, ← map_neg]
      apply q.cls_box hx.neg
      intro u; simpa [Set.mem_neg] using hs u
    intro U z hz
    simpa using this (show S.box q A (-z) from hz)

theorem box_add (ha : A.Nonempty) (hd : D.Nonempty) :
    S.box q (A+D) = S.box q A + S.box q D := by
  apply le_antisymm
  · refine box_le fun _ z hz hs => ?_
    obtain ⟨x,hx,hxa⟩ := hz.lift (fun z x => x ∈ A ∧ z-x ∈ D) (by
      intro u; obtain ⟨x,hx,y,hy,e⟩ := hs u
      exact ⟨x,hx,by simpa [← e]⟩)
    rw [show z = x + (z-x) by simp, map_add]
    exact Part.mem_add (q.cls_box hx fun u => (hxa u).1)
      (q.cls_box (hz.sub hx) fun u => (hxa u).2)
  · rw [Part.add_le_iff]
    intro U x y hx hy
    rw [box_apply ha] at hx
    rw [box_apply hd] at hy
    apply Part.of_loc
    apply (hx.and hy).mono
    rintro V a ⟨⟨x',hx',hxa,ex⟩,⟨y',hy',hyd,ey⟩⟩
    rw [(q.W M).res_add, ← ex, ← ey, ← map_add]
    exact q.cls_box (hx'.add hy') fun u => Set.add_mem_add (hxa u) (hyd u)

theorem box_sub (ha : A.Nonempty) (hd : D.Nonempty) :
    S.box q (A-D) = S.box q A - S.box q D := by
  rw [sub_eq_add_neg, box_add _ _ ha (by simpa), box_neg]
  rfl

@[simp]
theorem box_singleton_add (x : M) : S.box q ({x}+A) = S.box q A := by
  rcases A.eq_empty_or_nonempty with rfl | h
  · simp
  · rw [box_add _ _ (Set.singleton_nonempty _) h, box_singleton, Part.bot_eq_zero, zero_add]

theorem box_image_push (φ : M →+ N) :
    (S.box q A).image (q.push φ) = S.box q (φ '' A) := by
  apply le_antisymm
  · rw [Part.image_le_iff_le_preimage]
    refine box_le fun _ x hx hs => ?_
    rw [Part.preimage_apply, push_cls]
    exact q.cls_box (hx.map φ) fun u => ⟨_,hs u,rfl⟩
  · refine box_le fun _ y hy hs => ?_
    obtain ⟨x,hx,hxa⟩ := hy.lift (fun y x => x ∈ A ∧ φ x = y) hs
    rw [← show x.map φ = y by ext u; exact (hxa u).2, ← push_cls]
    exact Part.mem_image _ (q.cls_box hx fun u => (hxa u).1)

variable {q}

theorem box_image_modulo (h : q ≤ T) :
    (S.box q A).image (B.modulo h M) = S.box T A := by
  apply le_antisymm
  · rw [Part.image_le_iff_le_preimage]
    refine box_le fun _ x hx hs => ?_
    rw [Part.preimage_apply, modulo_cls]
    exact T.cls_box hx hs
  · refine box_le fun _ x hx hs => ?_
    rw [← B.modulo_cls h x]
    exact Part.mem_image _ (q.cls_box hx hs)

theorem push_zero_on_box {φ : M →+ N} (hφ : A.InjOn φ)
    {z : q.W M U} (hz : S.box q A z) (h : q.push φ z = 0) :
    z = 0 := by
  apply (q.W M).sheaf.sep
  apply ((q.classes_apply' z).mp hz).mono
  rintro V a (he|⟨x,⟨_,hxa⟩,he⟩)
  · simpa
  have hr : q.read (x.map φ) := by
    rw [← cls_eq_zero, ← push_cls, he, ← PreAb.Hom.natural, h, (q.W N).res_zero]
  rw [← he, (q.W M).res_zero, cls_eq_zero]
  exact fun u v huv => hφ (hxa u) (hxa v) (hr u v huv)

variable (q)

theorem box_iUnion {ι : Sort*} [Nonempty ι] (A : ι → Set M) (h : Directed (· ⊆ ·) A) :
    S.box q (⋃ i, A i) = ⨆ i, S.box q (A i) := by
  have hf : ∀ D : Set M, D.Finite → D ⊆ ⋃ i, A i → ∃ i, D ⊆ A i := by
    intro D hD
    induction D, hD using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨Classical.ofNonempty, Set.empty_subset _⟩
    | @insert x D _ _ ih =>
      simp only [Set.insert_subset_iff, Set.mem_iUnion]
      rintro ⟨⟨i,hxi⟩,hd⟩
      obtain ⟨j,hjd⟩ := ih hd
      obtain ⟨k,hik,hjk⟩ := h i j
      exact ⟨k,hik hxi,hjd.trans hjk⟩
  apply le_antisymm
  · refine box_le fun _ x hx hs => ?_
    obtain ⟨i,hi⟩ := hf _ x.range_finite (Set.range_subset_iff.mpr hs)
    exact (le_iSup (fun i => S.box q (A i)) i) (q.cls_box hx (Set.range_subset_iff.mp hi))
  · exact iSup_le fun i => box_mono le_rfl (Set.subset_iUnion A i)

/-- Alphabet measurement. -/
theorem h_box : h (S.box q A) ⊥ = S.info q A := by
  rw [box, h_classes _ (fun _ _ a _ hp => ⟨hp.1.pull a,fun _ => hp.2 _⟩)]
  apply le_antisymm
  · apply q.amount_le
    rintro U x ⟨hx,hxa⟩
    obtain ⟨y,hy,hxy⟩ := hx.lift (fun x (y : A) => y.val = x)
      (fun u => ⟨⟨_,hxa u⟩,rfl⟩)
    rw [← show y.map Subtype.val = x by ext u; exact hxy u, price_map _ Subtype.val_injective]
    exact S.price_le_info q hy
  · refine S.info_le q fun _ x hx => ?_
    rw [← q.price_map Subtype.val_injective]
    exact q.price_le_amount ⟨hx.map Subtype.val,fun u => (x u).2⟩

theorem h_box_univ :
    h (S.box q (Set.univ : Set M)) ⊥ = S.info q M := by
  rw [h_box]
  exact le_antisymm (S.info_emb q (Equiv.Set.univ M).toEmbedding)
    (S.info_emb q (Equiv.Set.univ M).symm.toEmbedding)

variable {S q}

theorem Width.h_box {r : ℝ} (hw : S.Width q r) (ha : A.Finite) :
    h (S.box q A) ⊥ = ENNReal.ofReal (r * Real.log A.ncard) := by
  rw [Privacy.h_box]
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · let : Finite A := ha
    let : Nonempty A := hne.to_subtype
    simpa using hw.info_eq A

end BSD.Probe.Stone.Privacy

end OAI.NumberTheory.BirchSwinnertonDyer
