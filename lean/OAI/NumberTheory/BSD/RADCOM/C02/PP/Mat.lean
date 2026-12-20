module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rows
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Field.Rat

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open scoped Classical

variable {ι : Type*} {A B C D : Rows ι}

/-- A denominator clearing the given rational. -/
def Clear (n : ℕ) (x : ℚ) := (n : ℚ) * x ∈ (Int.castRingHom ℚ).range

namespace Clear

variable {n m : ℕ} {x y : ℚ}

theorem out (h : Clear n x) : ∃ z : ℤ, (z : ℚ) = (n : ℚ) * x := h

theorem den (x : ℚ) : Clear x.den x := ⟨_, (Rat.den_mul_eq_num x).symm⟩

theorem one (n : ℕ) : Clear n 1 := by
  unfold Clear
  rw [mul_one]
  exact natCast_mem _ _

theorem zero (n : ℕ) : Clear n 0 := by
  unfold Clear
  rw [mul_zero]
  exact Subring.zero_mem _

theorem neg (h : Clear n x) : Clear n (-x) := by
  unfold Clear
  rw [mul_neg]
  exact Subring.neg_mem _ h

theorem add (h : Clear n x) (h' : Clear n y) : Clear n (x + y) := by
  unfold Clear
  rw [mul_add]
  exact Subring.add_mem _ h h'

theorem mul (h : Clear n x) (h' : Clear m y) : Clear (n * m) (x * y) := by
  unfold Clear
  rw [Nat.cast_mul, mul_mul_mul_comm]
  exact Subring.mul_mem _ h h'

theorem of_dvd (h : Clear n x) (d : n ∣ m) : Clear m x := by
  obtain ⟨k, rfl⟩ := d
  simpa only [mul_one] using h.mul (one k)

theorem sum {I : Type*} {f : I → ℚ} {s : Finset I} (h : ∀ i ∈ s, Clear n (f i)) :
    Clear n (∑ i ∈ s, f i) := by
  unfold Clear
  rw [Finset.mul_sum]
  exact Subring.sum_mem _ h

end Clear

/-- Uniformly denominator-bounded matrices, source to target. -/
structure Mat (A B : Rows ι) where
  val : ∀ i, Matrix (B i) (A i) ℚ
  bounded : ∃ n : ℕ, 0 < n ∧ ∀ i b a, Clear n (val i b a)

namespace Mat

instance : CoeFun (Mat A B) (fun _ => ∀ i, Matrix (B i) (A i) ℚ) := ⟨val⟩

theorem val_injective : Function.Injective (val (A := A) (B := B)) := by
  rintro ⟨f, _⟩ ⟨g, _⟩ (h : f = g)
  cases h
  rfl

@[ext] theorem ext {f g : Mat A B} (h : ∀ i, f i = g i) : f = g :=
  val_injective (funext h)

/-! ### ℚ-linear structure -/

instance : Zero (Mat A B) := ⟨⟨0, 1, Nat.one_pos, fun _ _ _ => .zero _⟩⟩

instance : Neg (Mat A B) where
  neg f := ⟨-f.val, by
    obtain ⟨n, hn, h⟩ := f.bounded
    exact ⟨n, hn, fun i b a => (h i b a).neg⟩⟩

instance : Add (Mat A B) where
  add f g := ⟨f.val + g.val, by
    obtain ⟨n, hn, h⟩ := f.bounded
    obtain ⟨m, hm, h'⟩ := g.bounded
    exact ⟨n * m, Nat.mul_pos hn hm, fun i b a =>
      ((h i b a).of_dvd (dvd_mul_right ..)).add ((h' i b a).of_dvd (dvd_mul_left ..))⟩⟩

instance : SMul ℚ (Mat A B) where
  smul q f := ⟨q • f.val, by
    obtain ⟨n, hn, h⟩ := f.bounded
    exact ⟨q.den * n, Nat.mul_pos (Rat.den_pos q) hn,
      fun i b a => (Clear.den q).mul (h i b a)⟩⟩

instance : Sub (Mat A B) where
  sub f g := ⟨f.val - g.val, by rw [sub_eq_add_neg]; exact (f + -g).bounded⟩

instance : SMul ℕ (Mat A B) where
  smul n f := ⟨n • f.val, by rw [← Nat.cast_smul_eq_nsmul ℚ]; exact ((n : ℚ) • f).bounded⟩

instance : SMul ℤ (Mat A B) where
  smul n f := ⟨n • f.val, by rw [← Int.cast_smul_eq_zsmul ℚ]; exact ((n : ℚ) • f).bounded⟩

instance : AddCommGroup (Mat A B) :=
  val_injective.addCommGroup val rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℚ (Mat A B) :=
  Function.Injective.module ℚ ⟨⟨val, rfl⟩, fun _ _ => rfl⟩ val_injective fun _ _ => rfl

@[simp] theorem zero_val (i) : (0 : Mat A B) i = 0 := rfl
@[simp] theorem add_val (f g : Mat A B) (i) : (f + g) i = f i + g i := rfl
@[simp] theorem sub_val (f g : Mat A B) (i) : (f - g) i = f i - g i := rfl
@[simp] theorem neg_val (f : Mat A B) (i) : (-f) i = -f i := rfl
@[simp] theorem smul_val (q : ℚ) (f : Mat A B) (i) : (q • f) i = q • f i := rfl

/-! ### Operations -/

def comp (f : Mat B C) (g : Mat A B) : Mat A C where
  val i := f i * g i
  bounded := by
    obtain ⟨n, hn, h⟩ := f.bounded
    obtain ⟨m, hm, h'⟩ := g.bounded
    exact ⟨n * m, Nat.mul_pos hn hm, fun i c a =>
      Clear.sum (fun b _ => (h i c b).mul (h' i b a))⟩

end Mat

scoped infixr:80 " ⋄ " => Mat.comp

namespace Mat

@[simp] theorem comp_val (f : Mat B C) (g : Mat A B) (i) : (f ⋄ g) i = f i * g i := rfl

def tr (f : Mat A B) : Mat B A where
  val i := (f i).transpose
  bounded := by
    obtain ⟨n, hn, h⟩ := f.bounded
    exact ⟨n, hn, fun i a b => h i b a⟩

@[simp] theorem tr_val (f : Mat A B) (i) : f.tr i = (f i).transpose := rfl

/-- Linearization of a family of functions. -/
def send (p : ∀ i, A i → B i) : Mat A B where
  val i := Matrix.of fun b a => if b = p i a then 1 else 0
  bounded := by
    refine ⟨1, Nat.one_pos, fun i b a => ?_⟩
    rw [Matrix.of_apply]
    split
    · exact .one _
    · exact .zero _

theorem send_apply (p : ∀ i, A i → B i) (i) [DecidableEq (B i)] (b a) :
    send (A := A) (B := B) p i b a = if b = p i a then 1 else 0 := by
  unfold send
  dsimp
  split <;> simp_all

def id : Mat A A := send fun _ a => a

@[simp] theorem id_val (i) [DecidableEq (A i)] : (id : Mat A A) i = 1 := by
  ext
  rw [id, send_apply, Matrix.one_apply]

def gate (g : A.Gate B) : Mat A B := send fun i => g i

def inl : Mat A (A.sum B) := send fun _ => .inl
def inr : Mat B (A.sum B) := send fun _ => .inr

def fst : Mat (A.sum B) A := inl.tr
def snd : Mat (A.sum B) B := inr.tr

/-- Kronecker product. -/
def prod (f : Mat A B) (g : Mat C D) : Mat (A.prod C) (B.prod D) where
  val i := Matrix.of fun bd ac => f i bd.1 ac.1 * g i bd.2 ac.2
  bounded := by
    obtain ⟨n, hn, h⟩ := f.bounded
    obtain ⟨m, hm, h'⟩ := g.bounded
    exact ⟨n * m, Nat.mul_pos hn hm, fun i bd ac =>
      (h i bd.1 ac.1).mul (h' i bd.2 ac.2)⟩

theorem prod_apply (f : Mat A B) (g : Mat C D) (i bd ac) :
    f.prod g i bd ac = f i bd.1 ac.1 * g i bd.2 ac.2 := rfl

end Mat

scoped infixr:81 " ⊡ " => Mat.prod

/-- Isomorphism: inverse is also uniformly denominator bounded. -/
structure Iso (A B : Rows ι) where
  hom : Mat A B
  inv : Mat B A
  inv_hom : inv ⋄ hom = .id
  hom_inv : hom ⋄ inv = .id

namespace Mat

/-- A constant rational matrix. -/
def const (ι : Type*) {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (m : Matrix J I ℚ) : Mat (Rows.const ι I) (Rows.const ι J) where
  val _ := m
  bounded := by
    refine ⟨∏ p : J × I, (m p.1 p.2).den, ?_, ?_⟩
    · exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _)
    · intro _ j i
      exact (Clear.den _).of_dvd (Finset.dvd_prod_of_mem
        (fun p : J × I => (m p.1 p.2).den) (Finset.mem_univ (j,i)))

@[simp] theorem const_val {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (m : Matrix J I ℚ) (i : ι) : const ι m i = m := rfl

end Mat
end OAI.NumberTheory.BSD.RADCOM.PP
