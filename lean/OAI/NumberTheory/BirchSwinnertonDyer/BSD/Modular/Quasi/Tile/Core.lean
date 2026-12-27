module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Symbol

/-!
Core definitions for the Tile formula.

Paint integral matrices M by values of the symbol X{1,−1}. At the
primes discarded in the rough series, use Mk if determinant not too
small (else paint zero). At the U-primes, the symbol is right Iwahori
invariant; we can sample it at Mk by its first column mod q (paint
zero if that column vanishes). At all other primes use identity.
The 'candidate' language packages the cases.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

namespace Tile

open Matrix

open Auto

def dyad : Nat.Primes := ⟨2,Nat.prime_two⟩

structure Spec where
  S : Finset Nat.Primes
  U : Finset Nat.Primes
  two : dyad ∈ S
  disjoint : Disjoint S U

variable {A : Type*} [AddCommGroup A]

structure Tuned (s : Spec) (X : Raw A) : Prop where
  central : Central X
  designated (q) (h : q ∈ s.U) : FixedAt q (iw q) X
  spherical (q) (h : q ∉ s.S) (h' : q ∉ s.U) : FixedAt q ⊤ X

def operator (s : Spec) (q : Nat.Primes) : AddMonoid.End (Raw A) :=
  if q ∈ s.U then up q else hecke q

abbrev Sq (R : Type*) := Matrix (Fin 2) (Fin 2) R

def castM (R : Type*) [CommRing R] : Mat →+* Sq R :=
  (Int.castRingHom R).mapMatrix

def col {R : Type*} (M : Sq R) (i : Fin 2) := M i 0


def target (q : Nat.Primes) (k : Khat) (M : Mat) : Sq ℚ_[q] :=
  castM _ M * (includeK q (k q)).mat

def shadow (q : Nat.Primes) (k : Khat) (M : Mat) : Sq (ZMod q) :=
  castM _ M * (reduceK q (k q)).mat

structure Candidate (s : Spec) (k : Khat) (M : Mat) (g : Auto.G) : Prop where
  bound (q) (h : q ∈ s.S) : ‖(2:ℚ_[q])‖ ≤ ‖((g q).det : ℚ_[q])‖
  exactAt (q) (h : q ∈ s.S) : (g q).mat = target q k M
  column (q) (h : q ∈ s.U) : ∃ u : GL2 ℤ_[q], includeK q u = g q ∧
    col (reduceK q u).mat = col (shadow q k M)
  other (q) (h : q ∉ s.S) (h' : q ∉ s.U) : g q ∈ (includeK q).range

open scoped Classical in
def paint (s : Spec) (X : Raw A) (k : Khat) (M : Mat) : A :=
  if h : ∃ g, Candidate s k M g then X h.choose (1:ℚ) (-1:ℚ) else 0

def point (x : Vec) : OnePoint ℚ := GL2.cuspOf (x 0) (x 1)

def eval (X : Raw A) (x y : Vec) (k : Khat) : A :=
  X (includeG k) (point x) (point y)

def P (s : Spec) (X : Raw A) (n : ℕ) (x y : Vec) (k : Khat) : A :=
  ink (paint s X k) x y (2*n)

def stripe (s : Spec) (X : Raw A) (k : Khat) : ℕ → A :=
  tile (paint s X k)

/-- The relations calculated through the Tile formula. -/
structure Laws (s : Spec) (X : Raw A) (k : Khat) : Prop where
  one : stripe s X k 1 = 4 • eval X left right k
  delete (q) (h : q ∈ s.S) (n) : stripe s X k (q.val*n) = 0
  hecke (q) (h : q ∉ s.S) (n) :
    stripe s (operator s q X) k n =
      stripe s X k (q.val*n) +
      if q ∉ s.U ∧ q.val ∣ n then q.val • stripe s X k (n/q.val) else 0

variable {s : Spec} {q : Nat.Primes}

theorem not_S (h : q ∈ s.U) : q ∉ s.S := fun t => Finset.disjoint_left.mp s.disjoint t h
theorem not_U (h : q ∈ s.S) : q ∉ s.U := Finset.disjoint_left.mp s.disjoint h

theorem odd_prime (h : q ∉ s.S) : Odd q.val :=
  q.property.odd_of_ne_two (fun e => h ((Subtype.ext e : q = dyad).symm ▸ s.two))

theorem stripe_p (X : Raw A) (k : Khat) (n) :
    stripe s X k n = P s X n left right k := rfl

variable (s)

theorem stripe_zero (k : Khat) : stripe s (0 : Raw A) k = 0 := by
  have : paint s (0 : Raw A) k = 0 := by funext M; simp [paint]
  rw [stripe, this, tile_zero]

theorem stripe_add (X Y : Raw A) (k : Khat) :
    stripe s (X+Y) k = stripe s X k + stripe s Y k := by
  have : paint s (X+Y) k = paint s X k + paint s Y k := by
    funext M; rw [Pi.add_apply]; unfold paint; split <;> simp
  rw [stripe, this, tile_add]; rfl

theorem stripe_sub (X Y : Raw A) (k : Khat) :
    stripe s (X-Y) k = stripe s X k - stripe s Y k := by
  rw [eq_sub_iff_add_eq, ← stripe_add, sub_add_cancel]

theorem stripe_smul {R : Type*} [Semiring R] [Module R A]
    (c : R) (X : Raw A) (k : Khat) :
    stripe s (c • X) k = c • stripe s X k := by
  have : paint s (c • X) k = c • paint s X k := by
    funext M; rw [Pi.smul_apply]; unfold paint; split <;> simp
  rw [stripe, this, tile_smul]; rfl

open OnePoint

@[simp] theorem point_left : point left = ∞ := by simp [point,left]
@[simp] theorem point_right : point right = (0:ℚ) := by simp [point,right]

theorem paint_ne (X : Raw A) {k M} (h : paint s X k M ≠ 0) :
    ∃ g, Candidate s k M g := by_contra fun t => h (by rw [paint, _root_.dite_eq_right t])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile
