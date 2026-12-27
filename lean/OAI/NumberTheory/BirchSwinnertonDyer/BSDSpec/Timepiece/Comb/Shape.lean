module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.LM.Tools
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
Matrix shape (vanishing off a relation); ring of coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u

variable {I J K : Type} {A B : Type*} [Ring A] [Ring B]

namespace LM

/-- The nonzero entries satisfy the given condition on row and column. -/
def Shape (x : LM I A) (p : Cell I → Cell I → Prop) : Prop :=
  ∀ i j, x.entry i j ≠ 0 → p i j

variable {p q : Cell I → Cell I → Prop}
variable {x y : LM I A}

lemma Shape.mono (h : x.Shape p) (hq : ∀ i j, p i j → q i j) : x.Shape q :=
  fun _ _ hij => hq _ _ (h _ _ hij)

lemma Shape.eq_zero (h : x.Shape p) {i j} (hij : ¬ p i j) : x.entry i j = 0 :=
  not_ne_iff.mp (mt (h _ _) hij)

lemma shape_iff : x.Shape p ↔ ∀ i j, ¬ p i j → x.entry i j = 0 :=
  ⟨fun h _ _ => h.eq_zero, fun h i j hx => by_contra fun hi => hx (h i j hi)⟩

@[simp] lemma shape_zero : (0 : LM I A).Shape p := by intro i j; simp

lemma Shape.neg (hx : x.Shape p) : (-x).Shape p := fun _ _ h => hx _ _ (by simpa using h)

lemma Shape.add (hx : x.Shape p) (hy : y.Shape p) : (x + y).Shape p :=
  shape_iff.mpr (fun _ _ hij => by simp [hx.eq_zero hij, hy.eq_zero hij])

lemma Shape.sub (hx : x.Shape p) (hy : y.Shape p) : (x - y).Shape p := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma shape_sum {ι : Type*} {s : Finset ι} {f : ι → LM I A}
    (h : ∀ i ∈ s, (f i).Shape p) : (∑ i ∈ s, f i).Shape p :=
  shape_iff.mpr (fun _ _ hij => by
    rw [entry_sum]
    exact Finset.sum_eq_zero (fun i hi => (h i hi).eq_zero hij))

lemma shape_iff_diagonal : x.Shape Eq ↔ x.Diagonal := shape_iff

lemma Diagonal.shape (h : x.Diagonal) : x.Shape Eq := shape_iff_diagonal.mpr h

lemma shape_diagonal (f : Cell I → A) : (diagonal f).Shape Eq := (diagonal_diagonal f).shape

lemma shape_one : (1 : LM I A).Shape Eq :=
  shape_iff.mpr (fun i j hij => by simp [entry_one, hij])

lemma Shape.mul (hx : x.Shape p) (hy : y.Shape q) :
    (x * y).Shape (fun i j => ∃ k, p i k ∧ q k j) := by
  intro i j hij
  rw [entry_mul] at hij
  obtain ⟨k, hk⟩ := finsum_witness hij
  exact ⟨k, hx _ _ (left_ne_zero_of_mul hk), hy _ _ (right_ne_zero_of_mul hk)⟩

lemma Shape.map (hx : x.Shape p) (f : A →+ B) : (x.map f).Shape p :=
  shape_iff.mpr (fun _ _ hij => by simp [hx.eq_zero hij])

lemma Shape.mapRing (hx : x.Shape p) (f : A →+* B) : (LM.mapRing f x).Shape p := hx.map _

lemma Shape.onAxes (hx : x.Shape p) (e : I ↪ J) :
    (Comb.onAxes e x).Shape (fun i j => Off e i j ∧ p (i ∘ e) (j ∘ e)) := by
  intro i j hij
  rw [entry_onAxes] at hij
  split at hij
  · exact ⟨‹_›, hx _ _ hij⟩
  · exact False.elim (hij rfl)

lemma shape_onAxes (e : I ↪ J) (x : LM I A) : (onAxes e x).Shape (Off e) :=
  shape_iff.mpr (fun _ _ hij => by simp [entry_onAxes, hij])

lemma Shape.block (hx : x.Shape p) (e : J ↪ I) (i j) :
    (x.block e i j).Shape (fun k l => p (plug e i k) (plug e j l)) :=
  fun _ _ h => hx _ _ h

/-! ### Entries in a subring -/

def Entries (x : LM I A) (R : Subring A) : Prop := ∀ i j, x.entry i j ∈ R

variable {R : Subring A}

lemma Entries.mono (hx : x.Entries R) {S : Subring A} (hs : R ≤ S) : x.Entries S :=
  fun i j => hs (hx i j)

@[simp] lemma entries_zero : (0 : LM I A).Entries R := by intro i j; simp

lemma Entries.neg (hx : x.Entries R) : (-x).Entries R :=
  fun i j => by rw [entry_neg]; exact neg_mem (hx _ _)

lemma Entries.add (hx : x.Entries R) (hy : y.Entries R) : (x+y).Entries R :=
  fun i j => by rw [entry_add]; exact add_mem (hx _ _) (hy _ _)

lemma Entries.sub (hx : x.Entries R) (hy : y.Entries R) : (x-y).Entries R :=
  fun i j => by rw [entry_sub]; exact sub_mem (hx _ _) (hy _ _)

lemma entries_sum {ι : Type*} {s : Finset ι} {f : ι → LM I A}
    (h : ∀ i ∈ s, (f i).Entries R) : (∑ i ∈ s, f i).Entries R :=
  fun _ _ => by rw [entry_sum]; exact sum_mem (fun i hi => h i hi _ _)

lemma entries_diagonal {f : Cell I → A} (h : ∀ i, f i ∈ R) :
    (diagonal f).Entries R :=
  fun _ _ => by rw [entry_diagonal]; split; apply h; exact R.zero_mem

@[simp] lemma entries_one : (1 : LM I A).Entries R :=
  fun _ _ => by rw [entry_one]; split <;> simp

lemma Entries.mul (hx : x.Entries R) (hy : y.Entries R) : (x*y).Entries R := by
  intro i j
  rw [entry_mul, finsum_eq_sum _ (x.mul_finite y i j)]
  exact sum_mem (fun _ _ => mul_mem (hx _ _) (hy _ _))

lemma Entries.pow (hx : x.Entries R) (n : ℕ) : (x ^ n).Entries R := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hx

lemma Entries.onAxes (hx : x.Entries R) (e : I ↪ J) : (Comb.onAxes e x).Entries R :=
  fun _ _ => by rw [entry_onAxes]; split; apply hx; exact R.zero_mem

lemma Entries.block (hx : x.Entries R) (e : J ↪ I) (i j) : (x.block e i j).Entries R :=
  fun _ _ => hx _ _

def Entries.lift (hx : x.Entries R) : LM I R :=
  Proper.matrix (f := fun i j => ⟨x.entry i j, hx i j⟩)
    (x.proper.mono (fun _ _ h he => h (Subtype.ext he)))

@[simp] lemma entry_lift (hx : x.Entries R) (i j) :
    (hx.lift.entry i j : A) = x.entry i j := rfl

@[simp] lemma mapRing_lift (hx : x.Entries R) : mapRing R.subtype hx.lift = x := ext (fun _ _ => rfl)

lemma mapRing_injective {f : A →+* B} (h : Injective f) : Injective (mapRing (I := I) f) :=
  map_injective (f := f.toAddMonoidHom) h

section Pi

variable {ι : Type*} {D : ι → Type*} [∀ k, Ring (D k)]

/-- Assemble a family of matrices with a common profile. -/
def assemble (x : ∀ k, LM I (D k)) (hp : Proper p) (hx : ∀ k, (x k).Shape p) :
    LM I (∀ k, D k) :=
  Proper.matrix (f := fun i j k => (x k).entry i j)
    (hp.mono (by
      intro i j h
      by_contra hij
      exact h (funext fun k => (hx k).eq_zero hij)))

@[simp] lemma entry_assemble (x : ∀ k, LM I (D k)) (hp : Proper p)
    (hx : ∀ k, (x k).Shape p) (i j k) :
    (assemble x hp hx).entry i j k = (x k).entry i j := rfl

@[simp] lemma mapRing_assemble (x : ∀ k, LM I (D k)) (hp : Proper p)
    (hx : ∀ k, (x k).Shape p) (k) :
    mapRing (Pi.evalRingHom D k) (assemble x hp hx) = x k :=
  ext (fun _ _ => rfl)

lemma eval_ext {x y : LM I (∀ k, D k)}
    (h : ∀ k, mapRing (Pi.evalRingHom D k) x = mapRing (Pi.evalRingHom D k) y) :
    x = y :=
  ext (fun i j => funext fun k => congrArg (fun z => z.entry i j) (h k))

end Pi

end LM

section

variable {κ : Type*} {D : κ → Type*} [∀ k, Ring (D k)]

/-- Common support bounds for a family of Laurent matrices. -/
def Uniform (M : ∀ k, LM I (D k)) : Prop :=
  Proper (fun i j => ∃ k, (M k).entry i j ≠ 0)

namespace Uniform

variable {M N : ∀ k, LM I (D k)}

lemma of_shape {p} (hp : Proper p) (h : ∀ k, (M k).Shape p) : Uniform M :=
  hp.mono (fun _ _ ⟨k, hk⟩ => h k _ _ hk)

lemma proper (h : Uniform M) : Proper (fun i j => ∃ k, (M k).entry i j ≠ 0) := h

lemma shape (M : ∀ k, LM I (D k)) (k) :
    (M k).Shape (fun i j => ∃ k, (M k).entry i j ≠ 0) :=
  fun _ _ hk => ⟨k, hk⟩

lemma zero : Uniform (fun k => (0 : LM I (D k))) :=
  of_shape .diagonal (fun _ => LM.shape_zero)

lemma one : Uniform (fun k => (1 : LM I (D k))) :=
  of_shape .diagonal (fun _ => LM.shape_one)

lemma diagonal (f : ∀ k, Cell I → D k) : Uniform (fun k => diagonal (f k)) :=
  of_shape .diagonal (fun _ => LM.shape_diagonal _)

lemma const (x : LM I A) : Uniform (fun _ : κ => x) :=
  of_shape x.proper (fun _ _ _ => id)

lemma neg (h : Uniform M) : Uniform (fun k => -M k) :=
  of_shape h.proper (fun _ => (shape M _).neg)

lemma add (h : Uniform M) (g : Uniform N) : Uniform (fun k => M k + N k) :=
  of_shape (h.proper.or g.proper) (fun k =>
    ((shape M k).mono (fun _ _ => Or.inl)).add ((shape N k).mono (fun _ _ => Or.inr)))

lemma sub (h : Uniform M) (g : Uniform N) : Uniform (fun k => M k - N k) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

lemma sum {ι : Type*} {s : Finset ι} {x : ι → ∀ k, LM I (D k)}
    (h : ∀ i ∈ s, Uniform (x i)) : Uniform (fun k => ∑ i ∈ s, x i k) := by
  induction s using Finset.induction with
  | empty => simpa using (zero (I := I) (D := D))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

lemma mul (h : Uniform M) (g : Uniform N) : Uniform (fun k => M k * N k) :=
  of_shape (h.proper.comp g.proper) (fun k => (shape M k).mul (shape N k))

lemma pow (h : Uniform M) (n : ℕ) : Uniform (fun k => M k ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one
  | succ n ih => simp only [pow_succ]; exact ih.mul h

lemma onAxes (h : Uniform M) (e : I ↪ J) : Uniform (fun k => onAxes e (M k)) :=
  of_shape (h.proper.onAxes e) (fun k => (shape M k).onAxes e)

lemma block (h : Uniform M) (e : J ↪ I) (i j) :
    Uniform (fun k => (M k).block e i j) :=
  of_shape (h.proper.block e i j) (fun k => (shape M k).block e i j)

lemma comp (h : Uniform M) {α : Type*} (f : α → κ) : Uniform (fun k => M (f k)) :=
  of_shape h.proper (fun _ => shape M _)

variable {E : κ → Type*} [∀ k, Ring (E k)]

lemma map (h : Uniform M) (f : ∀ k, D k →+ E k) :
    Uniform (fun k => (M k).map (f k)) :=
  of_shape h.proper (fun k => (shape M k).map _)

lemma mapRing (h : Uniform M) (f : ∀ k, D k →+* E k) :
    Uniform (fun k => LM.mapRing (f k) (M k)) :=
  of_shape h.proper (fun k => (shape M k).mapRing _)

/-- Product-enabled form. -/
def pi (h : Uniform M) : LM I (∀ k, D k) :=
  LM.assemble M h.proper (shape M)

@[simp] lemma entry_pi (h : Uniform M) (i j k) : h.pi.entry i j k = (M k).entry i j := rfl

@[simp] lemma mapRing_pi (h : Uniform M) (k) :
    LM.mapRing (Pi.evalRingHom D k) h.pi = M k := LM.mapRing_assemble ..

end Uniform
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
