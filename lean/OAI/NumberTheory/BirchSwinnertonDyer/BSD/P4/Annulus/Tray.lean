module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Ink


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus
open _root_.CategoryTheory CategoryTheory Category Preadditive

variable {D : Type*} [Category* D] [Preadditive D]

variable (D) in
/-- A space with a lattice. No conditions relating them, beyond injectivity. -/
structure Tray (p : ℕ) where
  space : D
  lat : D
  i : lat ⟶ space
  mono : Mono i := by infer_instance

namespace Tray

variable {p : ℕ} {X Y Z : Tray D p}
attribute [instance] mono

/-- The indicated p-power clears a space arrow with the given lattice arrow. -/
def Lifts (f : X.space ⟶ Y.space) (k : ℕ) (a : X.lat ⟶ Y.lat) : Prop :=
  a ≫ Y.i = p^k • (X.i ≫ f)

/-- Bounded map: carries lattice into lattice after scaling. -/
def Carry (f : X.space ⟶ Y.space) : Prop := ∃ k a, Lifts f k a

namespace Lifts
variable {k l : ℕ} {f g : X.space ⟶ Y.space} {a b : X.lat ⟶ Y.lat}

lemma higher (h : Lifts f k a) (m : ℕ) : Lifts f (m+k) (p^m • a) := by
  rw [Lifts, nsmul_comp, h, pow_add, mul_smul]

lemma neg (h : Lifts f k a) : Lifts (-f) k (-a) := by
  rw [Lifts, neg_comp, h, comp_neg, smul_neg]

lemma add (h : Lifts f k a) (s : Lifts g k b) : Lifts (f+g) k (a+b) := by
  rw [Lifts, add_comp, h, s, comp_add, smul_add]

lemma comp {g : Y.space ⟶ Z.space} {b : Y.lat ⟶ Z.lat}
    (h : Lifts f k a) (s : Lifts g l b) : Lifts (f ≫ g) (l+k) (a ≫ b) := by
  rw [Lifts, assoc, s, comp_nsmul, ← assoc, h, nsmul_comp, assoc, pow_add, mul_smul]

lemma ident (X : Tray D p) (k : ℕ) : Lifts (𝟙 X.space) k (p^k • 𝟙 _) := by
  rw [Lifts, nsmul_comp, comp_id, id_comp]

lemma zero (X Y : Tray D p) (k : ℕ) : Lifts (0 : X.space ⟶ Y.space) k 0 := by
  rw [Lifts, Limits.zero_comp, Limits.comp_zero, smul_zero]

lemma unique (h : Lifts f k a) (s : Lifts f k b) : a = b := by
  rw [← cancel_mono Y.i, h, s]

end Lifts

lemma Carry.both {f g : X.space ⟶ Y.space} (h : Carry f) (s : Carry g) :
    ∃ k a b, Lifts f k a ∧ Lifts g k b := by
  obtain ⟨k,a,h⟩ := h
  obtain ⟨l,b,s⟩ := s
  exact ⟨_,_,_,h.higher l, add_comm k l ▸ s.higher k⟩

lemma Carry.comp {f : X.space ⟶ Y.space} {g : Y.space ⟶ Z.space}
    (h : Carry f) (s : Carry g) : Carry (f ≫ g) := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,s⟩ := s
  exact ⟨_,_,h.comp s⟩

def group (X Y : Tray D p) : AddSubgroup (X.space ⟶ Y.space) where
  carrier := {f | Carry f}
  zero_mem' := ⟨_,_,Lifts.zero _ _ 0⟩
  neg_mem' := by rintro _ ⟨_,_,h⟩; exact ⟨_,_,h.neg⟩
  add_mem' := by
    intro _ _ f g
    obtain ⟨_,_,_,h,s⟩ := Carry.both f g
    exact ⟨_,_,h.add s⟩

instance : Category (Tray D p) where
  Hom X Y := group X Y
  id X := ⟨𝟙 _, _,_,Lifts.ident X 0⟩
  comp f g := ⟨f.1 ≫ g.1,Carry.comp f.2 g.2⟩
  id_comp f := Subtype.ext (id_comp f.1)
  comp_id f := Subtype.ext (comp_id f.1)
  assoc f g h := Subtype.ext (assoc f.1 g.1 h.1)

instance : Preadditive (Tray D p) where
  homGroup X Y := inferInstanceAs (AddCommGroup (group X Y))
  add_comp _ _ _ f g a := Subtype.ext (add_comp _ _ _ f.1 g.1 a.1)
  comp_add _ _ _ a f g := Subtype.ext (comp_add _ _ _ a.1 f.1 g.1)

/-- Forget lattice. -/
@[instance_reducible] def view : Tray D p ⥤ D where
  obj := space
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (view (D := D) (p := p)).Additive where
  map_add := by intros; rfl

instance : (view (D := D) (p := p)).Faithful where
  map_injective := Subtype.ext

lemma carry (f : X ⟶ Y) : Carry (view.map f) := f.2

lemma Lifts.zero_iff {f : X.space ⟶ Y.space} {a : X.lat ⟶ Y.lat} :
    Lifts f 0 a ↔ a ≫ Y.i = X.i ≫ f := by
  simp [Lifts]

/-- Integral pencil witnessing a rational one, on the same lattices. -/
structure Meets {X : ℤ → Tray D p} (R : Weft.Ink X)
    (K : Weft.Ink (fun i => (X i).lat)) : Prop where
  d₀ (i) : Lifts (view.map (R.d₀ i)) 0 (K.d₀ i)
  d₁ (i) : Lifts (view.map (R.d₁ i)) 0 (K.d₁ i)

end Tray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus
