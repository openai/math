module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Word
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Formal matrices in a category

Integral row-finite, by words. This representation avoids choosing equality of indices or
casting at composition. In fact no finiteness of the indices is needed in this file.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
  {I J K L : Type}

abbrev DMat (X : I → C) (Y : J → C) :=
  ∀ i, Word (Σ j, X i ⟶ Y j)

variable {X : I → C} {Y : J → C} {Z : K → C} {W : L → C}

@[instance_reducible] def DMat.seq (m : DMat X Y) (n : DMat Y Z) : DMat X Z :=
  fun i => (m i).bind fun a => (n a.1).map fun b => ⟨b.1, a.2 ≫ b.2⟩

scoped infixr:80 " ≫ₘ " => DMat.seq

namespace DMat

lemma seq_apply (m : DMat X Y) (n : DMat Y Z) (i) :
    (m ≫ₘ n) i = (m i).bind fun a => (n a.1).map fun b => ⟨b.1, a.2 ≫ b.2⟩ := rfl

@[simp] lemma seq_assoc (m : DMat X Y) (n : DMat Y Z) (p : DMat Z W) :
    (m ≫ₘ n) ≫ₘ p = m ≫ₘ n ≫ₘ p := by
  funext i
  simp [seq_apply]

@[simp] lemma zero_seq (m : DMat Y Z) :
    (0 : DMat X Y) ≫ₘ m = 0 := rfl

@[simp] lemma add_seq (x y : DMat X Y) (m : DMat Y Z) :
    (x + y) ≫ₘ m = x ≫ₘ m + y ≫ₘ m := rfl

@[simp] lemma neg_seq (x : DMat X Y) (m : DMat Y Z) :
    (-x) ≫ₘ m = -(x ≫ₘ m) := rfl

@[simp] lemma sub_seq (x y : DMat X Y) (m : DMat Y Z) :
    (x - y) ≫ₘ m = x ≫ₘ m - y ≫ₘ m := rfl

@[simp] lemma nsmul_seq (n : ℕ) (x : DMat X Y) (m : DMat Y Z) :
    (n • x) ≫ₘ m = n • x ≫ₘ m := rfl

@[simp] lemma zsmul_seq (n : ℤ) (x : DMat X Y) (m : DMat Y Z) :
    (n • x) ≫ₘ m = n • x ≫ₘ m := rfl

@[simp] lemma seq_zero (m : DMat X Y) :
    m ≫ₘ (0 : DMat Y Z) = 0 := by
  funext i; simp [seq_apply]

@[simp] lemma seq_add (m : DMat X Y) (x y : DMat Y Z) :
    m ≫ₘ (x + y) = m ≫ₘ x + m ≫ₘ y := by
  funext i; simp [seq_apply]

@[simp] lemma seq_neg (m : DMat X Y) (x : DMat Y Z) :
    m ≫ₘ (-x) = -(m ≫ₘ x) := by
  funext i; simp [seq_apply]

@[simp] lemma seq_sub (m : DMat X Y) (x y : DMat Y Z) :
    m ≫ₘ (x - y) = m ≫ₘ x - m ≫ₘ y := by
  funext i; simp [seq_apply]

@[simp] lemma seq_nsmul (m : DMat X Y) (n : ℕ) (x : DMat Y Z) :
    m ≫ₘ (n • x) = n • m ≫ₘ x := by
  funext i; simp [seq_apply]

@[simp] lemma seq_zsmul (m : DMat X Y) (n : ℤ) (x : DMat Y Z) :
    m ≫ₘ (n • x) = n • m ≫ₘ x := by
  funext i; simp [seq_apply]

lemma sum_seq {α : Type*} (s : Finset α) (m : α → DMat X Y) (n : DMat Y Z) :
    (∑ i ∈ s, m i) ≫ₘ n = ∑ i ∈ s, m i ≫ₘ n :=
  map_sum (AddMonoidHom.mk' (fun x : DMat X Y => x ≫ₘ n) (fun _ _ => rfl)) _ _

lemma seq_sum {α : Type*} (m : DMat X Y) (s : Finset α) (n : α → DMat Y Z) :
    m ≫ₘ (∑ i ∈ s, n i) = ∑ i ∈ s, m ≫ₘ n i :=
  map_sum (AddMonoidHom.mk' (fun x : DMat Y Z => m ≫ₘ x) (seq_add m)) _ _

section Single

@[instance_reducible] def single (t : I → J) (f : ∀ i, X i ⟶ Y (t i)) : DMat X Y :=
  fun i => Word.single ⟨t i, f i⟩

@[instance_reducible] def diag {Y : I → C} (f : ∀ i, X i ⟶ Y i) : DMat X Y :=
  single (fun i => i) f

@[instance_reducible] def id (X : I → C) : DMat X X :=
  diag (fun _ => 𝟙 _)

@[simp] lemma single_apply (t : I → J) (f : ∀ i, X i ⟶ Y (t i)) (i) :
    single (Y := Y) t f i = Word.single ⟨t i, f i⟩ := rfl

@[simp] lemma diag_apply {Y : I → C} (f : ∀ i, X i ⟶ Y i) (i) :
    diag f i = Word.single ⟨i, f i⟩ := rfl

@[simp] lemma id_apply (X : I → C) (i) :
    id X i = Word.single ⟨i, 𝟙 _⟩ := rfl

@[simp] lemma id_seq (m : DMat X Y) : id X ≫ₘ m = m := by
  funext i; simp [seq_apply]

@[simp] lemma seq_id (m : DMat X Y) : m ≫ₘ id Y = m := by
  funext i; simp [seq_apply]

lemma single_seq_single (t : I → J) (f : ∀ i, X i ⟶ Y (t i))
    (s : J → K) (g : ∀ j, Y j ⟶ Z (s j)) :
    single t f ≫ₘ single (Y := Z) s g = single (fun i => s (t i)) (fun i => f i ≫ g (t i)) := rfl

end Single

section Map

@[instance_reducible] def map (m : DMat X Y) (F : C ⥤ C') : DMat (fun i => F.obj (X i)) (fun j => F.obj (Y j)) :=
  fun i => (m i).map fun a => ⟨a.1, F.map a.2⟩

lemma map_apply (m : DMat X Y) (F : C ⥤ C') (i) :
    m.map F i = (m i).map fun a => ⟨a.1, F.map a.2⟩ := rfl

lemma map_map (m : DMat X Y) (F : C ⥤ C') (G : C' ⥤ C'') :
    (m.map F).map G = m.map (F ⋙ G) := rfl

lemma map_identity (m : DMat X Y) : m.map (𝟭 C) = m := rfl

@[simp] lemma map_seq (m : DMat X Y) (n : DMat Y Z) (F : C ⥤ C') :
    (m ≫ₘ n).map F = m.map F ≫ₘ n.map F := by
  funext i; simp [map_apply, seq_apply]

@[simp] lemma map_id (X : I → C) (F : C ⥤ C') :
    (id X).map F = id _ := by
  funext i; simp [map_apply]

lemma map_single (t : I → J) (f : ∀ i, X i ⟶ Y (t i)) (F : C ⥤ C') :
    (single (Y := Y) t f).map F = single t (fun i => F.map (f i)) := rfl

@[simp] lemma map_zero (F : C ⥤ C') :
    (0 : DMat X Y).map F = 0 := rfl

@[simp] lemma map_add (x y : DMat X Y) (F : C ⥤ C') :
    (x + y).map F = x.map F + y.map F := rfl

@[simp] lemma map_neg (x : DMat X Y) (F : C ⥤ C') :
    (-x).map F = -x.map F := rfl

@[simp] lemma map_sub (x y : DMat X Y) (F : C ⥤ C') :
    (x - y).map F = x.map F - y.map F := rfl

@[simp] lemma map_nsmul (n : ℕ) (x : DMat X Y) (F : C ⥤ C') :
    (n • x).map F = n • x.map F := rfl

@[simp] lemma map_zsmul (n : ℤ) (x : DMat X Y) (F : C ⥤ C') :
    (n • x).map F = n • x.map F := rfl

lemma map_sum {α : Type*} (s : Finset α) (m : α → DMat X Y) (F : C ⥤ C') :
    (∑ i ∈ s, m i).map F = ∑ i ∈ s, (m i).map F :=
  _root_.map_sum (AddMonoidHom.mk' (fun x : DMat X Y => x.map F) (fun _ _ => rfl)) _ _

lemma map_injective (F : C ⥤ C') [F.Faithful] :
    Function.Injective (fun m : DMat X Y => m.map F) := by
  intro m n e
  funext i
  have h : m.map F i = n.map F i := congrFun e i
  rw [map_apply, map_apply] at h
  refine Word.map_injective ?_ h
  rintro ⟨j,f⟩ ⟨j',g⟩ eq
  simp only [Sigma.mk.injEq] at eq
  obtain ⟨rfl, eq⟩ := eq
  rw [F.map_injective (eq_of_heq eq)]

variable {F G H : C ⥤ C'}

@[instance_reducible] def nat (X : I → C) (η : F ⟶ G) : DMat (fun i => F.obj (X i)) (fun i => G.obj (X i)) :=
  diag (fun i => η.app (X i))

lemma naturality (m : DMat X Y) (η : F ⟶ G) :
    m.map F ≫ₘ nat Y η = nat X η ≫ₘ m.map G := by
  funext i; simp [map_apply, seq_apply, nat]

lemma nat_id (X : I → C) : nat X (𝟙 F) = id _ := rfl

lemma nat_comp (X : I → C) (η : F ⟶ G) (θ : G ⟶ H) :
    nat X (η ≫ θ) = nat X η ≫ₘ nat X θ := rfl

end Map

section Degree

/-- A matrix respects degrees with specified shift: degree of source equals
degree of target plus this shift. Thus this is the degree of a pullback. -/
def Deg (m : DMat X Y) (p : I → ℤ) (q : J → ℤ) (k : ℤ) : Prop :=
  ∀ i, (m i).All fun a => p i = q a.1 + k

namespace Deg

variable {p : I → ℤ} {q : J → ℤ} {r : K → ℤ} {k l : ℤ}
  {x y : DMat X Y}

lemma of_forall (h : ∀ i j, p i = q j + k) : x.Deg p q k :=
  fun i => .of_forall fun a => h i a.1

lemma adjust {p' : I → ℤ} {q' : J → ℤ} (hx : x.Deg p q k)
    (h : ∀ i j, p i = q j + k → p' i = q' j + l) : x.Deg p' q' l :=
  fun i => (hx i).mono fun a => h i a.1

lemma of_eq (hx : x.Deg p q k) (e : k = l) : x.Deg p q l := e ▸ hx

lemma zero :
    (0 : DMat X Y).Deg p q k :=
  fun _ => .zero

lemma add (hx : x.Deg p q k) (hy : y.Deg p q k) :
    (x + y).Deg p q k :=
  fun i => .add (hx i) (hy i)

lemma neg (hx : x.Deg p q k) :
    (-x).Deg p q k :=
  fun i => .neg (hx i)

lemma sub (hx : x.Deg p q k) (hy : y.Deg p q k) :
    (x - y).Deg p q k :=
  fun i => .sub (hx i) (hy i)

lemma nsmul (hx : x.Deg p q k) (n : ℕ) :
    (n • x).Deg p q k :=
  fun i => .nsmul (hx i) n

lemma zsmul (hx : x.Deg p q k) (n : ℤ) :
    (n • x).Deg p q k :=
  fun i => .zsmul (hx i) n

lemma sum {α : Type*} {s : Finset α} {m : α → DMat X Y} (h : ∀ a ∈ s, (m a).Deg p q k) :
    (∑ a ∈ s, m a).Deg p q k := by
  intro i
  rw [Finset.sum_apply]
  exact .sum fun a ha => h a ha i

lemma seq {n : DMat Y Z} (hx : x.Deg p q k) (hn : n.Deg q r l) :
    (x ≫ₘ n).Deg p r (k+l) :=
  fun i => (hx i).bind fun a ha => (hn a.1).map fun b hb => by
    change p i = r b.1 + _
    omega

lemma single {t : I → J} {f : ∀ i, X i ⟶ Y (t i)} (h : ∀ i, p i = q (t i) + k) :
    (single (Y := Y) t f).Deg p q k :=
  fun i => .single (h i)

lemma diag {Y : I → C} {f : ∀ i, X i ⟶ Y i} : (diag f).Deg p p 0 :=
  single fun _ => (add_zero _).symm

lemma id : (id X).Deg p p 0 := diag

lemma map (hx : x.Deg p q k) (F : C ⥤ C') : (x.map F).Deg p q k :=
  fun i => (hx i).map fun _ h => h

lemma nat {F G : C ⥤ C'} {η : F ⟶ G} : (nat X η).Deg p p 0 := diag

end Deg
end Degree
end DMat
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
