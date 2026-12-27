module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BimodBasic

/-! Split cancellation and finite biproducts for mobile objects. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.Bimod

variable {C : Type*} [Category C] [Preadditive C] (B : Bimod C)
variable {X Y Z X' Y' Z' : C}

theorem cancel_pre (f : X ⟶ Y) [IsSplitEpi f] {a b : B.Hom Y Z} :
    B.pre f a = B.pre f b ↔ a = b := by
  obtain ⟨s⟩ := IsSplitEpi.exists_splitEpi (f := f)
  constructor
  · intro h
    have := congrArg (B.pre s.section_) h
    simpa only [← comp_pre, SplitEpi.id, id_pre] using this
  · rintro rfl
    rfl

theorem cancel_post (f : Y ⟶ Z) [IsSplitMono f] {a b : B.Hom X Y} :
    B.post a f = B.post b f ↔ a = b := by
  obtain ⟨r⟩ := IsSplitMono.exists_splitMono (f := f)
  constructor
  · intro h
    have := congrArg (fun x => B.post x r.retraction) h
    simpa only [post_post, SplitMono.id, post_id] using this
  · rintro rfl
    rfl

namespace Square
variable {B} {a : B.Hom X X'} {b : B.Hom Y Y'} {c : B.Hom Z Z'}
variable {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}

theorem sub {i : X ⟶ Y} {i' : X' ⟶ Y'}
    (h : B.Square a b f f') (k : B.Square a b i i') :
    B.Square a b (f - i) (f' - i') := by
  rw [Square, post_sub, sub_pre, h, k]

theorem cancel_left [IsSplitEpi f] (h : B.Square a b f f') :
    B.Square a c (f ≫ g) (f' ≫ g') ↔ B.Square b c g g' := by
  rw [Square, h.post, comp_pre, cancel_pre]
  rfl

theorem cancel_right [IsSplitMono g'] (k : B.Square b c g g') :
    B.Square a c (f ≫ g) (f' ≫ g') ↔ B.Square a b f f' := by
  rw [Square, ← post_post, comp_pre, ← k, ← pre_post, cancel_post]
  rfl

theorem inv [IsIso f] [IsIso f'] (h : B.Square a b f f') :
    B.Square b a (inv f) (inv f') := by
  rw [← h.cancel_left, IsIso.hom_inv_id, IsIso.hom_inv_id]
  exact Square.id ..

end Square

theorem Square.unique_source {B : Bimod C} {a a' : B.Hom X X'} {b : B.Hom Y Y'}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} [IsSplitMono f']
    (h : B.Square a b f f') (k : B.Square a' b f f') : a = a' :=
  (B.cancel_post f').mp (h.trans k.symm)

theorem Square.unique_target {B : Bimod C} {a : B.Hom X X'} {b b' : B.Hom Y Y'}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} [IsSplitEpi f]
    (h : B.Square a b f f') (k : B.Square a b' f f') : b = b' :=
  (B.cancel_pre f).mp (h.symm.trans k)

/-- Transport an action by an isomorphism. -/
def transport (a : B.Hom X X) (e : X ≅ Y) : B.Hom Y Y :=
  B.pre e.inv (B.post a e.hom)

@[simp] theorem equivar_transport_hom (a : B.Hom X X) (e : X ≅ Y) :
    B.Equivar e.hom a (B.transport a e) := by
  rw [transport, Equivar, Square, ← comp_pre, Iso.hom_inv_id, id_pre]

@[simp] theorem equivar_transport_inv (a : B.Hom X X) (e : X ≅ Y) :
    B.Equivar e.inv (B.transport a e) a := by
  rw [transport, Equivar, Square, pre_post, post_post, Iso.hom_inv_id, post_id]

@[simp] theorem transport_refl (a : B.Hom X X) : B.transport a (Iso.refl X) = a := by
  simp [transport]

section Bicone
variable {J : Type*} [Fintype J] {F : J → C}

/-- Block-diagonal action. -/
def diag (b : Bicone F) (a : ∀ j, B.Hom (F j) (F j)) : B.Hom b.pt b.pt :=
  ∑ j, B.pre (b.π j) (B.post (a j) (b.ι j))

@[simp] theorem equivar_diag_ι (b : Bicone F) (a : ∀ j, B.Hom (F j) (F j)) (j : J) :
    B.Equivar (b.ι j) (a j) (B.diag b a) := by
  rw [Equivar, Square, diag, pre_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [← comp_pre, b.ι_π, _root_.dite_eq_left rfl, eqToHom_refl, id_pre]
  · intro k _ h
    rw [← comp_pre, b.ι_π, _root_.dite_eq_right (Ne.symm h), zero_pre]

@[simp] theorem equivar_diag_π (b : Bicone F) (a : ∀ j, B.Hom (F j) (F j)) (j : J) :
    B.Equivar (b.π j) (B.diag b a) (a j) := by
  rw [Equivar, Square, diag, sum_post, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [pre_post, post_post, b.ι_π, _root_.dite_eq_left rfl, eqToHom_refl, post_id]
  · intro k _ h
    rw [pre_post, post_post, b.ι_π, _root_.dite_eq_right h, post_zero, pre_zero]

theorem pre_ext (f : ∀ j, F j ⟶ X) (s : ∀ j, X ⟶ F j) (h : ∑ j, s j ≫ f j = 𝟙 X)
    {a b : B.Hom X Y} (H : ∀ j, B.pre (f j) a = B.pre (f j) b) : a = b := by
  rw [← B.id_pre a, ← B.id_pre b, ← h]
  simp only [sum_pre, comp_pre, H]

theorem post_ext (f : ∀ j, Y ⟶ F j) (s : ∀ j, F j ⟶ Y) (h : ∑ j, f j ≫ s j = 𝟙 Y)
    {a b : B.Hom X Y} (H : ∀ j, B.post a (f j) = B.post b (f j)) : a = b := by
  rw [← B.post_id a, ← B.post_id b, ← h]
  simp only [post_sum, ← post_post, H]

theorem square_of_pre {a : B.Hom X X} {b : B.Hom Y Y} {c : ∀ j, B.Hom (F j) (F j)}
    (f : ∀ j, F j ⟶ X) (s : ∀ j, X ⟶ F j) (h : ∑ j, s j ≫ f j = 𝟙 X)
    (hf : ∀ j, B.Equivar (f j) (c j) a)
    {g : X ⟶ Y} (H : ∀ j, B.Equivar (f j ≫ g) (c j) b) : B.Equivar g a b := by
  apply B.pre_ext f s h
  intro j
  rw [← (hf j).post, H j, comp_pre]

theorem square_of_post {a : B.Hom X X} {b : B.Hom Y Y} {c : ∀ j, B.Hom (F j) (F j)}
    (f : ∀ j, Y ⟶ F j) (s : ∀ j, F j ⟶ Y) (h : ∑ j, f j ≫ s j = 𝟙 Y)
    (hf : ∀ j, B.Equivar (f j) b (c j))
    {g : X ⟶ Y} (H : ∀ j, B.Equivar (g ≫ f j) a (c j)) : B.Equivar g a b := by
  apply B.post_ext f s h
  intro j
  rw [post_post, H j, pre_post, hf j, comp_pre]

abbrev mobileBicone (M : J → B.Mobile) (b : Bicone (fun j => (M j).obj)) :
    Bicone M where
  pt := ⟨b.pt, B.diag b (fun j => (M j).act)⟩
  π j := ⟨b.π j, B.equivar_diag_π b (fun j => (M j).act) j⟩
  ι j := ⟨b.ι j, B.equivar_diag_ι b (fun j => (M j).act) j⟩
  ι_π i j := by
    apply Subtype.ext
    change b.ι i ≫ b.π j = _
    rw [b.ι_π]
    split
    · subst j; rfl
    · rfl

theorem mobile_total (M : J → B.Mobile) (b : Bicone (fun j => (M j).obj))
    (h : ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt) :
    ∑ j, (B.mobileBicone M b).π j ≫ (B.mobileBicone M b).ι j =
      𝟙 (B.mobileBicone M b).pt := by
  apply B.forget.map_injective
  rw [B.forget.map_sum]
  exact h

end Bicone

instance [HasFiniteBiproducts C] : HasFiniteBiproducts B.Mobile where
  out _ := ⟨fun M =>
    hasBiproduct_of_total _ (B.mobile_total M (biproduct.bicone _) biproduct.total)⟩

/-- Sandwich an action. Used e.g. for restricting to a split summand. -/
def transfer (a : B.Hom X X) (i : Y ⟶ X) (p : X ⟶ Y) : B.Hom Y Y :=
  B.pre i (B.post a p)

theorem transfer_transfer (a : B.Hom X X) (i : Y ⟶ X) (p : X ⟶ Y)
    (j : Z ⟶ Y) (q : Y ⟶ Z) :
    B.transfer (B.transfer a i p) j q = B.transfer a (j ≫ i) (p ≫ q) := by
  simp [transfer]

@[simp] theorem transfer_same (a : B.Hom X X) :
    B.transfer a (𝟙 _) (𝟙 _) = a := by simp [transfer]

variable {B} {a : B.Hom X X} {b : B.Hom Y Y} {i : Y ⟶ X} {p : X ⟶ Y}

theorem Square.transfer_of_in (h : B.Equivar i b a) (hi : i ≫ p = 𝟙 _) :
    B.transfer a i p = b := by
  rw [transfer, ← pre_post, ← h, post_post, hi, post_id]

theorem Square.transfer_of_out (h : B.Equivar p a b) (hi : i ≫ p = 𝟙 _) :
    B.transfer a i p = b := by
  rw [transfer, h, ← comp_pre, hi, id_pre]

/-- Restrict to an equivariant direct summand. -/
theorem Square.split_idempotent (h : B.Equivar (p ≫ i) a a) (hi : i ≫ p = 𝟙 _) :
    B.Equivar i (B.transfer a i p) a ∧ B.Equivar p a (B.transfer a i p) := by
  constructor
  · rw [Equivar, Square, transfer, pre_post, post_post, h, ← comp_pre,
      ← Category.assoc, hi, Category.id_comp]
  · rw [Equivar, Square, transfer, ← comp_pre, ← pre_post, ← h, post_post,
      Category.assoc, hi, Category.comp_id]

/-- A split cokernel inherits an action. -/
theorem Square.split_coker (h : B.Equivar i b a)
    {q : X ⟶ Z} (hq : i ≫ q = 0) {s : Z ⟶ X}
    (total : p ≫ i + q ≫ s = 𝟙 X) :
    B.Equivar q a (B.transfer a s q) := by
  have hz : B.pre (p ≫ i) (B.post a q) = 0 := by
    rw [comp_pre, ← pre_post, ← h, post_post, hq, post_zero, pre_zero]
  rw [Equivar, Square, transfer, ← comp_pre]
  calc
    _ = B.pre (p ≫ i + q ≫ s) (B.post a q) := by rw [total, id_pre]
    _ = _ := by rw [add_pre, hz, zero_add]

/-- A split kernel inherits an action. -/
theorem Square.split_ker (h : B.Equivar p a b)
    {j : Z ⟶ X} (hj : j ≫ p = 0) {r : X ⟶ Z}
    (total : r ≫ j + p ≫ i = 𝟙 X) :
    B.Equivar j (B.transfer a j r) a := by
  have hz : B.post (B.pre j a) (p ≫ i) = 0 := by
    rw [← post_post, pre_post, h, ← comp_pre, hj, zero_pre, zero_post]
  rw [Equivar, Square, transfer, ← pre_post, post_post]
  symm
  calc
    _ = B.post (B.pre j a) (r ≫ j + p ≫ i) := by rw [total, post_id]
    _ = _ := by rw [post_add, hz, add_zero]

end BSD.Bimod

end OAI.NumberTheory.BirchSwinnertonDyer
