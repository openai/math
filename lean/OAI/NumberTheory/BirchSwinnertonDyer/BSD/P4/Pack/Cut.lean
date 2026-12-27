module
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Matrix.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack

/-- Countable orthogonal idempotents. -/
@[ext] structure Cut (R : Type*) [Ring R] where
  e : ℕ → R
  idem (n) : e n * e n = e n
  orth {m n} : m ≠ n → e m * e n = 0

namespace Cut

variable {R S T : Type*} [Ring R] [Ring S] [Ring T]

/-- The cuts jointly detect operators. -/
def Separates (C : Cut R) : Prop :=
  ∀ ⦃x y : R⦄, (∀ n, C.e n * x = C.e n * y) → x = y

/-- `X` assembles a sequence of operators `x` along the cuts `C`. -/
structure Has (C : Cut R) (x : ℕ → R) (X : R) : Prop where
  piece (n) : C.e n * X = C.e n * x n

/-- The assembly, if it exists. -/
def pack (C : Cut R) (x : ℕ → R) : R :=
  open Classical in if h : ∃ X, C.Has x X then h.choose else 0

/-- Conditional closure. Used for support subrings. -/
def Closed (C : Cut R) (s : Subring R) : Prop :=
  (∀ n, C.e n ∈ s) → ∀ ⦃x : ℕ → R⦄ ⦃X⦄,
    C.Has x X → (∀ n, x n ∈ s) → X ∈ s

/-- Ring change. -/
def map (C : Cut R) (f : R →+* S) : Cut S where
  e n := f (C.e n)
  idem n := by rw [← map_mul, C.idem]
  orth h := by rw [← map_mul, C.orth h, map_zero]

@[simp] lemma map_e (C : Cut R) (f : R →+* S) (n) :
    (C.map f).e n = f (C.e n) := rfl

@[simp] lemma map_map (C : Cut R) (f : R →+* S) (g : S →+* T) :
    (C.map f).map g = C.map (g.comp f) := rfl

namespace Has

variable {C : Cut R} {x y : ℕ → R} {X Y : R}

lemma eq_of_same (hx : C.Has x X) (hC : C.Separates) (hy : C.Has x Y) :
    X = Y :=
  hC fun n => (hx.piece n).trans (hy.piece n).symm

lemma congr_cut (hx : C.Has x X) (h : ∀ n, C.e n * x n = C.e n * y n) :
    C.Has y X where
  piece n := (hx.piece n).trans (h n)

lemma congr (hx : C.Has x X) (h : ∀ n, x n = y n) : C.Has y X :=
  funext h ▸ hx

lemma eq_of_eq (hx : C.Has x X) (hC : C.Separates) (hy : C.Has y Y)
    (h : ∀ n, x n = y n) :
    X = Y := (hx.congr h).eq_of_same hC hy

lemma to_pack (hx : C.Has x X) : C.Has x (C.pack x) := by
  unfold Cut.pack
  split
  · exact Exists.choose_spec _
  · rename_i h; exact (h ⟨X, hx⟩).elim

lemma eq (hx : C.Has x X) (hC : C.Separates) : C.pack x = X :=
  hx.to_pack.eq_of_same hC hx

lemma map (hx : C.Has x X) (f : R →+* S) :
    (C.map f).Has (fun n => f (x n)) (f X) where
  piece n := by rw [map_e, ← map_mul, ← map_mul, hx.piece]

lemma of_map (f : R →+* S) (hf : Function.Injective f)
    (hx : (C.map f).Has (fun n => f (x n)) (f X)) : C.Has x X where
  piece n := hf (by simp only [map_mul]; exact hx.piece n)

end Has

lemma Separates.of_map {C : Cut R} (f : R →+* S) (hf : Function.Injective f)
    (hc : (C.map f).Separates) : C.Separates := by
  intro x y h
  exact hf (hc (fun n => by rw [map_e, ← map_mul, ← map_mul, h]))

lemma Closed.comap {C : Cut R} {s : Subring S} (f : R →+* S)
    (h : (C.map f).Closed s) : C.Closed (s.comap f) :=
  fun he _ _ ha hx => h he (ha.map f) hx

end Cut

/-! ## Matrices with colored wires -/

variable {R S : Type*} [Ring R] [Ring S]
variable {l m n : Type*}

/-- Row scaling. -/
def rs (a : m → R) (M : Matrix m n R) : Matrix m n R :=
  Matrix.of fun i j => a i * M i j

section
variable (a : m → R) (M M' : Matrix m n R)
@[simp] lemma rs_apply (i j) : rs a M i j = a i * M i j := rfl

lemma rs_mul [Fintype n] (N : Matrix n l R) :
    rs a M * N = rs a (M * N) := by
  ext; simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]

lemma rs_add : rs a (M+M') = rs a M + rs a M' := by ext; simp [mul_add]

lemma rs_neg : rs a (-M) = -(rs a M) := by ext; simp
end

/-- Intertwining diagonal matrices. -/
def Slide (a : m → R) (M : Matrix m n R) (b : n → R) : Prop :=
  ∀ i j, a i * M i j = M i j * b j

namespace Slide

variable {a : m → R} {b : n → R} {c : l → R} {M M' : Matrix m n R}

lemma mul [Fintype n] {N : Matrix n l R} (h : Slide a M b) (h' : Slide b N c) :
    Slide a (M * N) c := by
  intro i j
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, h, mul_assoc, h', ← mul_assoc]

lemma through [Fintype n] (h : Slide a M b) (N : Matrix n l R) :
    rs a (M * N) = M * rs b N := by
  ext i j
  simp only [Matrix.mul_apply, rs_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, h, mul_assoc]

lemma one [DecidableEq n] : Slide b (1 : Matrix n n R) b := by
  intro i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma zero : Slide a (0 : Matrix m n R) b := by intro i j; simp

lemma add (h : Slide a M b) (h' : Slide a M' b) :
    Slide a (M+M') b := by
  intro i j
  rw [Matrix.add_apply, mul_add, add_mul, h, h']

lemma neg (h : Slide a M b) : Slide a (-M) b := by
  intro i j; rw [Matrix.neg_apply, mul_neg, neg_mul, h]

lemma map (h : Slide a M b) (f : R →+* S) :
    Slide (fun i => f (a i)) (M.map f) (fun j => f (b j)) := by
  intro i j; rw [Matrix.map_apply, ← map_mul, ← map_mul, h]

end Slide

abbrev Tint := Option ℕ

/-- Two faces of the packing window. On the global side we test on
successive cuts `e`, on the local side in corresponding corners `d`. -/
@[ext] structure Window (R : Type*) [Ring R] where
  cut : Tint → Cut R
  d : ℕ → R

namespace Window
variable (W : Window R)

def map (f : R →+* S) : Window S where
  cut t := (W.cut t).map f
  d i := f (W.d i)

abbrev Separates : Prop := ∀ t, (W.cut t).Separates

abbrev e (t : m → Tint) (k : ℕ) (i : m) := (W.cut (t i)).e k

abbrev loc (k : ℕ) (_ : m) := W.d k

structure Mat (t : m → Tint) (u : n → Tint) (x : ℕ → Matrix m n R)
    (X : Matrix m n R) : Prop where
  slide k : Slide (W.e t k) X (W.e u k)
  piece k : rs (W.e t k) X = rs (W.e t k) (x k)

def packMat (t : m → Tint) (x : ℕ → Matrix m n R) : Matrix m n R :=
  Matrix.of fun i j => (W.cut (t i)).pack (fun k => x k i j)

namespace Mat
variable {W}
variable {t : m → Tint} {u : n → Tint} {x y : ℕ → Matrix m n R} {X Y : Matrix m n R}

lemma entry (hx : W.Mat t u x X) (i j) :
    (W.cut (t i)).Has (fun k => x k i j) (X i j) :=
  ⟨fun k => congrArg (fun M => M i j) (hx.piece k)⟩

lemma of_entry (sep : W.Separates)
    (h : ∀ k, Slide (W.e t k) (x k) (W.e u k))
    (hx : ∀ i j, (W.cut (t i)).Has (fun k => x k i j) (X i j)) :
    W.Mat t u x X where
  piece k := Matrix.ext fun i j => (hx i j).piece k
  slide k i j := by
    apply sep (t i)
    intro r
    simp only [e] at *
    rw [← mul_assoc, ← mul_assoc, (hx i j).piece, h, mul_assoc (x r i j)]
    by_cases g : r = k
    · subst k; rw [Cut.idem, Cut.idem, (hx i j).piece, h]
    · rw [Cut.orth _ g, Cut.orth _ g, zero_mul, mul_zero]

lemma eq_of_same (hx : W.Mat t u x X) (sep : W.Separates)
    (hy : W.Mat t u x Y) : X = Y :=
  Matrix.ext fun i j => (hx.entry i j).eq_of_same (sep _) (hy.entry i j)

lemma congr_cut (hx : W.Mat t u x X)
    (h : ∀ k, rs (W.e t k) (x k) = rs (W.e t k) (y k)) :
    W.Mat t u y X :=
  ⟨hx.slide, fun k => (hx.piece k).trans (h k)⟩

lemma congr (hx : W.Mat t u x X) (h : ∀ n, x n = y n) : W.Mat t u y X :=
  funext h ▸ hx

lemma eq_of_eq (hx : W.Mat t u x X) (sep : W.Separates)
    (hy : W.Mat t u y Y) (h : ∀ n, x n = y n) :
    X = Y := (hx.congr h).eq_of_same sep hy

lemma mul [Fintype n] {v : l → Tint} {y : ℕ → Matrix n l R} {Y : Matrix n l R}
    (hx : W.Mat t u x X) (hy : W.Mat u v y Y) :
    W.Mat t v (fun k => x k * y k) (X * Y) where
  slide k := (hx.slide k).mul (hy.slide k)
  piece k := by
    rw [(hx.slide k).through, hy.piece, ← (hx.slide k).through, ← rs_mul, hx.piece, rs_mul]

lemma const (h : ∀ k, Slide (W.e t k) X (W.e u k)) :
    W.Mat t u (fun _ => X) X := ⟨h, fun _ => rfl⟩

end Mat
end Window
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
