module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DMat.Biprod

/-!
# Submatrices

For predicates on the vertex indices, restrict a matrix to those rows and columns.
Restriction commutes definitionally with mapping along functors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

namespace Word

variable {A : Type u}

open Classical in
/-- Word conditional on a proposition, zero otherwise. Branches when run, so that
binding such a word still has direct computational behavior. -/
@[instance_reducible] def guarded (p : Prop) (w : p → Word A) : Word A where
  run f := if h : p then (w h).run f else 0
  good := by
    by_cases h : p
    · simp only [_root_.dite_eq_left h]
      exact (w h).good
    · simp only [_root_.dite_eq_right h]
      exact Good.zero

lemma guarded_pos {p : Prop} (h : p) (w : p → Word A) : guarded p w = w h :=
  ext fun _ _ _ => _root_.dite_eq_left h

lemma guarded_neg {p : Prop} (h : ¬ p) (w : p → Word A) : guarded p w = 0 :=
  ext fun _ _ _ => _root_.dite_eq_right h

end Word

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {I J K : Type} {X : I → C} {Y : J → C} {Z : K → C}
  {p : I → Prop} {q : J → Prop} {r : K → Prop}

namespace DMat

/-- Restrict family by a predicate. -/
abbrev subfam (X : I → C) (p : I → Prop) : Subtype p → C := fun i => X i.1

/-- Inclusion. -/
@[instance_reducible] def subIn (X : I → C) (p : I → Prop) :
    DMat (subfam X p) X := single Subtype.val (fun _ => 𝟙 _)

/-- Projection, zero on the complementary family. -/
@[instance_reducible] def subOut (X : I → C) (p : I → Prop) :
    DMat X (subfam X p) :=
  fun i => Word.guarded (p i) fun h => Word.single ⟨⟨i,h⟩, 𝟙 _⟩

lemma subIn_apply (X : I → C) (p : I → Prop) (i) :
    subIn X p i = Word.single ⟨i.1, 𝟙 _⟩ := rfl

lemma subOut_pos (X : I → C) {i : I} (h : p i) :
    subOut X p i = Word.single ⟨⟨i,h⟩, 𝟙 _⟩ :=
  Word.guarded_pos h _

lemma subOut_neg (X : I → C) {i : I} (h : ¬ p i) : subOut X p i = 0 :=
  Word.guarded_neg h _

lemma subIn_seq (p : I → Prop) (a : DMat X Y) (i : Subtype p) :
    (subIn X p ≫ₘ a) i = a i.1 := by
  simp [seq_apply, subIn_apply]

lemma subOut_seq_pos (a : DMat (subfam X p) Y) {i : I} (h : p i) :
    (subOut X p ≫ₘ a) i = a ⟨i,h⟩ := by
  simp [seq_apply, subOut_pos X h]

lemma subOut_seq_neg (a : DMat (subfam X p) Y) {i : I} (h : ¬ p i) :
    (subOut X p ≫ₘ a) i = 0 := by
  simp [seq_apply, subOut_neg X h]

lemma subIn_subOut (X : I → C) (p : I → Prop) : subIn X p ≫ₘ subOut X p = id _ := by
  funext i; rw [subIn_seq, subOut_pos X i.property]; rfl

lemma subIn_subOut_disjoint (X : I → C) {p q : I → Prop} (h : ∀ i, p i → ¬ q i) :
    subIn X p ≫ₘ subOut X q = 0 := by
  funext i; rw [subIn_seq, subOut_neg X (h _ i.property)]; rfl

abbrev no (p : I → Prop) : I → Prop := fun i => ¬ p i

lemma sub_total (X : I → C) (p : I → Prop) :
    subOut X (no p) ≫ₘ subIn X (no p) + subOut X p ≫ₘ subIn X p = id X := by
  funext i
  rw [Pi.add_apply]
  by_cases h : p i
  · rw [subOut_seq_neg _ (show ¬ no p i from fun h' => h' h), subOut_seq_pos _ h, zero_add]
    rfl
  · rw [subOut_seq_pos _ (show no p i from h), subOut_seq_neg _ h, add_zero]
    rfl

/-- Split into the complement and the predicate (in this order). -/
@[instance_reducible] def subBiprod (X : I → C) (p : I → Prop) :
    Biprod (subfam X (no p)) (subfam X p) X where
  inl := subIn X (no p)
  inr := subIn X p
  fst := subOut X (no p)
  snd := subOut X p
  inl_fst := subIn_subOut ..
  inl_snd := subIn_subOut_disjoint X (fun _ h => h)
  inr_fst := subIn_subOut_disjoint X (fun _ h h' => h' h)
  inr_snd := subIn_subOut ..
  total := sub_total X p

lemma map_subIn (X : I → C) (p : I → Prop) (F : C ⥤ C') :
    (subIn X p).map F = subIn (fun i => F.obj (X i)) p := by
  funext i
  simp [map, subIn_apply]

lemma map_subOut (X : I → C) (p : I → Prop) (F : C ⥤ C') :
    (subOut X p).map F = subOut (fun i => F.obj (X i)) p := by
  funext i
  by_cases h : p i
  · simp [map, subOut_pos _ h]
  · simp [map, subOut_neg _ h]

variable {d : I → ℤ} {d' : Subtype p → ℤ} {n : ℤ}

lemma Deg.subIn (h : ∀ i, d' i = d i.1 + n) :
    (subIn X p).Deg d' d n :=
  Deg.single h

lemma Deg.subOut (h : ∀ i, d i.val = d' i + n) :
    (subOut X p).Deg d d' n := by
  intro i
  by_cases hi : p i
  · rw [subOut_pos _ hi]
    exact .single (h ⟨i,hi⟩)
  · rw [subOut_neg _ hi]
    exact .zero

/-- Submatrix. -/
@[instance_reducible] def cut (a : DMat X Y) (p : I → Prop) (q : J → Prop) :
    DMat (subfam X p) (subfam Y q) :=
  fun i => (a i.1).bind fun b =>
    Word.guarded (q b.1) fun h => Word.single ⟨⟨b.1,h⟩, b.2⟩

lemma map_cut (a : DMat X Y) (p : I → Prop) (q : J → Prop) (F : C ⥤ C') :
    (a.cut p q).map F = (a.map F).cut p q := rfl

@[simp] lemma cut_zero (p : I → Prop) (q : J → Prop) :
    (0 : DMat X Y).cut p q = 0 := rfl

@[simp] lemma cut_add (x y : DMat X Y) (p : I → Prop) (q : J → Prop) :
    (x + y).cut p q = x.cut p q + y.cut p q := rfl

@[simp] lemma cut_neg (x : DMat X Y) (p : I → Prop) (q : J → Prop) :
    (-x).cut p q = -x.cut p q := rfl

@[simp] lemma cut_sub (x y : DMat X Y) (p : I → Prop) (q : J → Prop) :
    (x - y).cut p q = x.cut p q - y.cut p q := rfl

@[simp] lemma cut_nsmul (n : ℕ) (x : DMat X Y) (p : I → Prop) (q : J → Prop) :
    (n • x).cut p q = n • x.cut p q := rfl

@[simp] lemma cut_zsmul (n : ℤ) (x : DMat X Y) (p : I → Prop) (q : J → Prop) :
    (n • x).cut p q = n • x.cut p q := rfl

lemma cut_eq (a : DMat X Y) (p : I → Prop) (q : J → Prop) :
    a.cut p q = subIn X p ≫ₘ a ≫ₘ subOut Y q := by
  funext i
  rw [subIn_seq, seq_apply]
  unfold cut
  congr 1
  funext b
  by_cases h : q b.1
  · rw [Word.guarded_pos h, subOut_pos _ h]
    simp
  · rw [Word.guarded_neg h, subOut_neg _ h]
    simp

lemma Deg.cut {a : DMat X Y} {e : J → ℤ} (ha : a.Deg d e n)
    (p : I → Prop) (q : J → Prop) :
    (a.cut p q).Deg (fun i => d i.1) (fun j => e j.1) n := by
  rw [cut_eq]
  have hd : (DMat.subIn X p).Deg (fun i => d i.1) d 0 := .subIn (fun _ => by simp)
  have he : (DMat.subOut Y q).Deg e (fun j => e j.1) 0 := .subOut (fun _ => by simp)
  exact (hd.seq (ha.seq he)).of_eq (by simp)

@[simp] lemma cut_id (X : I → C) (p : I → Prop) :
    (id X).cut p p = id _ := by rw [cut_eq, id_seq, subIn_subOut]

lemma seq_split (q : J → Prop) (a : DMat X Y) (b : DMat Y Z) :
    a ≫ₘ b =
      a ≫ₘ subOut Y (no q) ≫ₘ subIn Y (no q) ≫ₘ b +
      a ≫ₘ subOut Y q ≫ₘ subIn Y q ≫ₘ b := by
  calc a ≫ₘ b = a ≫ₘ id Y ≫ₘ b := by simp
    _ = _ := by rw [← sub_total Y q]; simp

lemma cut_seq (p : I → Prop) (q : J → Prop) (r : K → Prop) (a : DMat X Y) (b : DMat Y Z) :
    (a ≫ₘ b).cut p r =
      a.cut p (no q) ≫ₘ b.cut (no q) r + a.cut p q ≫ₘ b.cut q r := by
  rw [seq_split q a b]
  simp [cut_eq]

lemma in_split (a : DMat X Y) (p : I → Prop) (q : J → Prop) :
    subIn X p ≫ₘ a =
      a.cut p (no q) ≫ₘ subIn Y (no q) + a.cut p q ≫ₘ subIn Y q := by
  conv_lhs => rw [← seq_id a, seq_split q a]
  simp [cut_eq]

lemma out_split (a : DMat X Y) (p : I → Prop) (q : J → Prop) :
    a ≫ₘ subOut Y q =
      subOut X (no p) ≫ₘ a.cut (no p) q + subOut X p ≫ₘ a.cut p q := by
  conv_lhs => rw [← id_seq a, seq_split p _ a]
  simp [cut_eq]

/-- Block-triangular: rows satisfying p take values in q. -/
def Sends (a : DMat X Y) (p : I → Prop) (q : J → Prop) : Prop :=
  ∀ i, p i → (a i).All (fun b => q b.1)

namespace Sends

variable {a : DMat X Y} {b : DMat Y Z}

lemma id : (DMat.id X).Sends p p :=
  fun _ h => .single h

lemma zero : (0 : DMat X Y).Sends p q :=
  fun _ _ => .zero

lemma seq (ha : a.Sends p q) (hb : b.Sends q r) : (a ≫ₘ b).Sends p r :=
  fun i hi => (ha i hi).bind fun _ hs => (hb _ hs).map fun _ ht => ht

lemma map (ha : a.Sends p q) (F : C ⥤ C') : (a.map F).Sends p q :=
  fun i hi => (ha i hi).map fun _ h => h

lemma van (ha : a.Sends p q) : a.cut p (no q) = 0 := by
  funext i
  exact (ha i.1 i.property).bind_zero fun s hs => Word.guarded_neg (fun h => h hs) _

lemma subIn_seq (ha : a.Sends p q) : subIn X p ≫ₘ a = a.cut p q ≫ₘ subIn Y q := by
  rw [in_split a p q, ha.van, zero_seq, zero_add]

lemma seq_subOut (ha : a.Sends p q) :
    a ≫ₘ subOut Y (no q) = subOut X (no p) ≫ₘ a.cut (no p) (no q) := by
  rw [out_split a p, ha.van, seq_zero, add_zero]

lemma cut_seq (ha : a.Sends p q) (b : DMat Y Z) (r : K → Prop) :
    (a ≫ₘ b).cut p r = a.cut p q ≫ₘ b.cut q r := by
  rw [DMat.cut_seq p q, ha.van, zero_seq, zero_add]

lemma seq_cut (hb : b.Sends q r) (a : DMat X Y) (p : I → Prop) :
    (a ≫ₘ b).cut p (no r) = a.cut p (no q) ≫ₘ b.cut (no q) (no r) := by
  rw [DMat.cut_seq p q, hb.van, seq_zero, add_zero]

end Sends
end DMat
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
