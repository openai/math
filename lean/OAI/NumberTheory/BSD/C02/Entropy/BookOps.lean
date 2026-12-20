module

public import OAI.NumberTheory.BSD.C02.Entropy.Pages

/-!
# Operations on books

`P : Book s`, a single page of the entropy predicate category.

* `P.map` is additive on quasi maps and zero on non-quasi maps.
  In fact maps of negatives, and sums where all but one input are tiny,
  have unconditional computation rules.
* `P.split A B` identifies the object of the product with the product of objects.
* `P.prod` is the corresponding operation on cuts.
* We give formulas for pair, row, product maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Book

open ShaFiniteness ShaFiniteness.Stage.Obj HeckeWeil.Ent HeckeWeil.AR

variable {s : HeckeWeil.Ent.Scale} (P : Book s) {A B D E : Reg s}

theorem map_eq_of_ae {f g : Value A B} (h : ∀ᶠ i in s.l, f i = g i) :
    P.map f = P.map g :=
  P.map_congr <| Tiny.of_ae_zero <| h.mono fun _ hi ↦ by simp [hi]

@[simp] theorem map_zero : P.map (0 : Value A B) = 0 := by
  have h := P.map_add (f := 0) (g := 0) (A := A) (B := B) .zero .zero
  simpa using h

theorem map_tiny {f : Value A B} (hf : Tiny f) : P.map f = 0 := by
  rw [P.map_congr (g := 0) (by simpa using hf), P.map_zero]

@[simp] theorem map_neg (f : Value A B) : P.map (-f) = - P.map f := by
  by_cases h : Quasi f
  · rw [eq_neg_iff_add_eq_zero, ← P.map_add h.neg h, neg_add_cancel, P.map_zero]
  · rw [P.map_junk h, P.map_junk (fun h' ↦ h (by simpa using h'.neg)), neg_zero]

theorem map_sub {f g : Value A B} (hf : Quasi f) (hg : Quasi g) :
    P.map (f - g) = P.map f - P.map g := by
  rw [sub_eq_add_neg, P.map_add hf hg.neg, P.map_neg, sub_eq_add_neg]

theorem map_comp_apply {f : Value A B} {g : Value B D}
    (hg : Quasi g) (hf : Quasi f) (x : P.ob D) :
    P.map (g ∘ₑ f) x = P.map f (P.map g x) := by
  rw [P.map_comp hg hf, Hom.comp_apply]

theorem map_sum {ι : Type*} (s : Finset ι) {f : ι → Value A B} (hf : ∀ i ∈ s, Quasi (f i)) :
    P.map (∑ i ∈ s, f i) = ∑ i ∈ s, P.map (f i) := by
  classical
  suffices Quasi (∑ i ∈ s, f i) ∧ P.map (∑ i ∈ s, f i) = ∑ i ∈ s, P.map (f i) from this.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨qs,h⟩ := ih (fun _ hi ↦ hf _ (Finset.mem_insert_of_mem hi))
    have qi := hf i (Finset.mem_insert_self ..)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, P.map_add qi qs, h]
    exact ⟨qi.add qs, rfl⟩

@[simp] theorem inl_fst (a : P.ob A) :
    P.map (Value.inl A B) (P.map (Value.fst A B) a) = a := by
  rw [← P.map_comp_apply .fst .inl]
  exact congr($(P.map_id A) a)

@[simp] theorem inr_snd (b : P.ob B) :
    P.map (Value.inr A B) (P.map (Value.snd A B) b) = b := by
  rw [← P.map_comp_apply .snd .inr]
  exact congr($(P.map_id B) b)

@[simp] theorem inl_snd (b : P.ob B) :
    P.map (Value.inl A B) (P.map (Value.snd A B) b) = 0 := by
  rw [← P.map_comp_apply .snd .inl]
  exact congr($(P.map_zero (A := A) (B := B)) b)

@[simp] theorem inr_fst (a : P.ob A) :
    P.map (Value.inr A B) (P.map (Value.fst A B) a) = 0 := by
  rw [← P.map_comp_apply .fst .inr]
  exact congr($(P.map_zero (A := B) (B := A)) a)

@[simp] theorem fst_inl_add_snd_inr (z : P.ob (A ×ₑ B)) :
    P.map (Value.fst A B) (P.map (Value.inl A B) z) +
      P.map (Value.snd A B) (P.map (Value.inr A B) z) = z := by
  rw [← P.map_comp_apply .inl .fst, ← P.map_comp_apply .inr .snd,
    ← Hom.add_apply, ← P.map_add (Quasi.inl.comp .fst) (Quasi.inr.comp .snd)]
  have : Value.inl A B ∘ₑ Value.fst A B + Value.inr A B ∘ₑ Value.snd A B = Value.id _ := by
    ext <;> simp
  rw [this, P.map_id]
  rfl

/-- Canonical identification on binary products. -/
def split (A B : Reg s) : P.ob (A ×ₑ B) ≅ₒ P.ob A ×ₒ P.ob B where
  hom := (P.map (.inl A B)).prod (P.map (.inr A B))
  bijective := by
    let g (z : P.ob A ×ₒ P.ob B) :=
      P.map (Value.fst A B) z.1 + P.map (Value.snd A B) z.2
    constructor
    · exact Function.LeftInverse.injective (g := g) fun x ↦ P.fst_inl_add_snd_inr x
    · rintro ⟨x,y⟩
      refine ⟨g (x,y), ?_⟩
      simp [g]

theorem split_apply (z : P.ob (A ×ₑ B)) :
    P.split A B z = (P.map (Value.inl A B) z, P.map (Value.inr A B) z) := rfl

theorem split_symm_apply (z : P.ob A ×ₒ P.ob B) :
    (P.split A B).symm z = P.map (Value.fst A B) z.1 + P.map (Value.snd A B) z.2 := by
  apply (P.split A B).injective
  rw [Iso.apply_symm_apply]
  simp [P.split_apply]

theorem mem_prod {z : P.ob (A ×ₑ B)} {X : P.Cut A} {Y : P.Cut B} :
    z ∈ P.prod X Y ↔
      P.map (Value.inl A B) z ∈ X ∧ P.map (Value.inr A B) z ∈ Y := by
  rw [prod, ShaFiniteness.Stage.Obj.Cut.mem_sup]
  simp only [Hom.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    simpa using And.intro ha hb
  · rintro ⟨ha,hb⟩
    exact ⟨_, ⟨_,ha,rfl⟩, _, ⟨_,hb,rfl⟩, P.fst_inl_add_snd_inr z⟩

theorem prod_eq (X : P.Cut A) (Y : P.Cut B) :
    P.prod X Y = (P.split A B).hom.comap (X.prod Y) :=
  ShaFiniteness.Stage.Obj.Cut.ext fun _ ↦ P.mem_prod

@[simp] theorem split_map_prod (X : P.Cut A) (Y : P.Cut B) :
    (P.split A B).hom.map (P.prod X Y) = X.prod Y := by
  rw [prod_eq]
  exact Hom.map_comap_of_surjective (P.split A B).surjective _

@[simp] theorem len_prod (X : P.Cut A) (Y : P.Cut B) :
    len (P.prod X Y) = len X + len Y := by
  rw [← Hom.len_map_of_injective (P.split A B).injective, split_map_prod,
    ShaFiniteness.Stage.Obj.Cut.len_prod]

@[simp] theorem prod_bot (X : P.Cut A) :
    P.prod X (⊥ : P.Cut B) = (P.map (Value.fst A B)).map X := by
  simp [prod]

@[simp] theorem bot_prod (Y : P.Cut B) :
    P.prod (⊥ : P.Cut A) Y = (P.map (Value.snd A B)).map Y := by
  simp [prod]

@[simp] theorem prod_top_top :
    P.prod (⊤ : P.Cut A) (⊤ : P.Cut B) = ⊤ := by
  ext; simp [P.mem_prod]

theorem map_pair_apply {f : Value D A} {g : Value D B} (hf : Quasi f) (hg : Quasi g)
    (z : P.ob (A ×ₑ B)) :
    P.map (f.pair g) z =
      P.map f (P.map (Value.inl A B) z) + P.map g (P.map (Value.inr A B) z) := by
  have e : f.pair g = Value.inl A B ∘ₑ f + Value.inr A B ∘ₑ g := by ext <;> simp
  rw [e, P.map_add (Quasi.inl.comp hf) (Quasi.inr.comp hg), P.map_comp .inl hf, P.map_comp .inr hg]
  rfl

theorem map_row_apply {f : Value A D} {g : Value B D} (hf : Quasi f) (hg : Quasi g)
    (z : P.ob D) :
    P.map (f.row g) z =
      P.map (Value.fst A B) (P.map f z) + P.map (Value.snd A B) (P.map g z) := by
  change P.map (f ∘ₑ Value.fst A B + g ∘ₑ Value.snd A B) z = _
  rw [P.map_add (hf.comp .fst) (hg.comp .snd), P.map_comp hf .fst, P.map_comp hg .snd]
  rfl

theorem map_prod_apply {f : Value D A} {g : Value E B} (hf : Quasi f) (hg : Quasi g)
    (z : P.ob (A ×ₑ B)) :
    P.map (f.prod g) z =
      P.map (Value.fst D E) (P.map f (P.map (Value.inl A B) z)) +
        P.map (Value.snd D E) (P.map g (P.map (Value.inr A B) z)) := by
  change P.map ((f ∘ₑ Value.fst D E).pair (g ∘ₑ Value.snd D E)) z = _
  rw [map_pair_apply _ (hf.comp .fst) (hg.comp .snd),
    map_comp_apply _ hf .fst, map_comp_apply _ hg .snd]

theorem pair_map_prod {f : Value D A} {g : Value D B} (hf : Quasi f) (hg : Quasi g)
    (X : P.Cut A) (Y : P.Cut B) :
    (P.map (f.pair g)).map (P.prod X Y) = (P.map f).map X ⊔ (P.map g).map Y := by
  rw [prod, Hom.map_sup, ← Hom.comp_map, ← Hom.comp_map,
    ← P.map_comp .fst (hf.pair hg), ← P.map_comp .snd (hf.pair hg)]
  rfl

theorem row_comap_prod {f : Value A D} {g : Value B D} (hf : Quasi f) (hg : Quasi g)
    (X : P.Cut A) (Y : P.Cut B) :
    (P.map (f.row g)).comap (P.prod X Y) = (P.map f).comap X ⊓ (P.map g).comap Y := by
  ext
  simp [mem_prod, P.map_row_apply hf hg]

theorem prod_map_prod {f : Value D A} {g : Value E B} (hf : Quasi f) (hg : Quasi g)
    (X : P.Cut A) (Y : P.Cut B) :
    (P.map (f.prod g)).map (P.prod X Y) =
      P.prod ((P.map f).map X) ((P.map g).map Y) := by
  exact (P.pair_map_prod (hf.comp .fst) (hg.comp .snd) X Y).trans (by
    rw [P.map_comp hf .fst, P.map_comp hg .snd, Hom.comp_map, Hom.comp_map]
    rfl)

@[simp] theorem inl_map_prod (X : P.Cut A) (Y : P.Cut B) :
    (P.map (Value.inl A B)).map (P.prod X Y) = X := by
  change ((fst (P.ob A) (P.ob B)).comp (P.split A B).hom).map _ = _
  rw [Hom.comp_map, split_map_prod, fst_map_prod]

@[simp] theorem inr_map_prod (X : P.Cut A) (Y : P.Cut B) :
    (P.map (Value.inr A B)).map (P.prod X Y) = Y := by
  change ((snd (P.ob A) (P.ob B)).comp (P.split A B).hom).map _ = _
  rw [Hom.comp_map, split_map_prod, snd_map_prod]

end OAI.NumberTheory.BSD.C02.Book
