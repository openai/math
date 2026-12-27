module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Poly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.Scale

/-!
# Binomial expansion: interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression

open Filter

universe u
variable {I K : Type}

structure Chord (P : K → Pencil) where
  x : TSec P
  u : TSec P
  v : TSec P
  add : x.s = u.s + v.s
  r : ℚ≥0
  pos : 0 < r
  m : ℕ
  S : Fin m → Bend
  cover : Interiors S

variable {R : Type*} [CommRing R]

namespace Chord
variable {P : K → Pencil} (a : Chord P)

def left (j) := a.r * (a.S j).l
def right (j) := a.r * (a.S j).r

def Eqn (T : TSec P → ℚ≥0 → R) (w : Fin a.m → R) : Prop :=
  T a.x a.r = ∑ j, T a.u (a.left j) * T a.v (a.right j) * w j

variable [Finite K]

def flat (j) := (a.S j).flat a.u a.v a.r
def sharp (j) := (a.S j).sharp a.u a.v a.r

end Chord

variable [Algebra ℚ R]

def Narrow {d : Type} (f : Filtration d R) (N C : ℕ) (y : R) : Prop :=
  ∃ B, f.Has y B ∧ ∀ i, (B i).length ≤ (C:ℝ) / N

def Coupon {d : Type} (f : Filtration d R) (N C : ℕ) (y : R) (B : Box d) : Prop :=
  f.Has y (B + window N C) ∧ Narrow f N C y

variable [Fintype K]

structure Dime (f : Filtration (Coord I K) R) (P : K → Pencil) (i : I) (N C : ℕ) where
  T : TSec P → ℚ≥0 → R
  has (x r) : f.Has (T x r) (onAxis i (x.box r) + window N C)
  correct {s t : Twist P} : s.Clears t →
    ∃ y, f.Has y (window N C) ∧ s.mult T = t.mult T * y
  split (a : Chord P) :
    ∃ w, a.Eqn T w ∧ ∀ j, f.Has (w j) (onAxis i (a.flat j) + window N C)
  mono (x y r) : Narrow f N C (T (.monomial P x y) r)
  scalar {a : Qbar} (ha : IsIntegral ℤ a) (hne : a ≠ 0) (r : ℚ≥0) :
    let x := TSec.scalar P ha hne
    ∃ (b : ℕ) (y : Fin b → R), (b:ℝ) ≤ C * (1 + N * (r:ℝ) * x.height) ∧
      T x r = ∑ j, y j ∧ ∀ j, Coupon f N C (y j) (onAxis i (x.box r))

variable {f : Filtration (Coord I K) R} {G : Type} {N : ℕ}

def Powered (z : Step f N) (D : Dictionary G R) (ε : ℝ) (x : R) (B : Box (Coord I K)) : Prop :=
  f.Has x (B + Box.ball ε) ∧
  ∃ k ∈ dyadic, k ≤ N^10 ∧ ∃ p, D.eval z p = x^k ∧
    D.Profile N (k • (B + Box.ball ε)) ((k:ℝ) * gauge K N) 0 p

variable {P : K → Pencil}

def Success (i : I) (C J : ℕ) (ε : ℝ) (p : Finset (TSec P × ℚ≥0))
    (q : Finset (Chord P)) (n : ℕ) : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℚ A] {g : Filtration (Coord I K) A}
    (z : Step g n) (d : Dime g P i n C) (U : Finset A), U.card ≤ J →
      (∀ y ∈ U, g.Has y (window n C)) →
    Offer g n (n * gauge K n) 0 (gauge K n) fun _ D =>
      (∀ a ∈ p, Powered z D ε (d.T a.1 a.2) (onAxis i (a.1.box a.2))) ∧
      (∀ a ∈ q, ∃ w, a.Eqn d.T w ∧ ∀ j, Powered z D ε (w j) (onAxis i (a.sharp j))) ∧
      ∀ y ∈ U, Powered z D ε y 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression
