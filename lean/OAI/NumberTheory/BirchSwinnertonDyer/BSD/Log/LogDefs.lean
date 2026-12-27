module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ScaledModerate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ControlDefs
public import Mathlib.Algebra.Ring.Subring.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound

namespace BSD.Log

universe r

/-- Budget. The effective parameters are scale `scale (b.T i)` and
relative size `1 + |b.v i|`, so signed inputs are harmless. -/
structure Budget (I : Type) where
  v : I → ℝ
  T : I → ℝ

variable {I J : Type}

namespace Budget

variable (b : Budget I)

/-- Ordinary budget (scale `1`). -/
def basic (w : I → ℝ) : Budget I := ⟨w, 0⟩

/-- Size parameter. -/
def u : I → ℝ := fun i => scale (b.T i) * (1 + |b.v i|)


@[instance_reducible] def comp (r : J → I) : Budget J := ⟨fun j => b.v (r j), fun j => b.T (r j)⟩

def bump : Budget (I × ℕ) :=
  ⟨fun ij => |b.v ij.1| + ij.2, fun ij => b.T ij.1⟩

/-- Dominated budget comparison. In practice the old and new scales
are often identical; one may also decrease the scale (while keeping
the size domination). -/
structure Le (b' : Budget I) : Prop where
  rel : Poly b'.v b.v
  scaleRatio : Poly b'.v (fun i => scale (b.T i) / scale (b'.T i))
  scaleRatio' : Poly b'.v (fun i => scale (b'.T i) / scale (b.T i))

/-- Matrix size bound. -/
def Fits (n : I → Shape) : Prop :=
  ScaledModerate b.v b.T (fun i => Fintype.card (n i))

end Budget

/-- Rank of matrices over a ring. We do not need Sylvester identities
here, merely a subadditive rank bounded under composition. Normalized
so that the identity of size one has rank one. -/
structure Rank (R : Type r) [Ring R] where
  mat : ∀ {m n : Type} [Fintype m] [Fintype n], Matrix m n R → ℝ
  nonneg : ∀ {m n : Type} [Fintype m] [Fintype n] (x : Matrix m n R), 0 ≤ mat x
  eq_zero_iff : ∀ {m n : Type} [Fintype m] [Fintype n] (x : Matrix m n R), mat x = 0 ↔ x = 0
  add_le : ∀ {m n : Type} [Fintype m] [Fintype n] (x y : Matrix m n R),
    mat (x+y) ≤ mat x + mat y
  mul_le_left : ∀ {m n k : Type} [Fintype m] [Fintype n] [Fintype k]
    (x : Matrix m n R) (y : Matrix n k R), mat (x*y) ≤ mat x
  mul_le_right : ∀ {m n k : Type} [Fintype m] [Fintype n] [Fintype k]
    (x : Matrix m n R) (y : Matrix n k R), mat (x*y) ≤ mat y
  normalized : mat (1 : Matrix Unit Unit R) = 1

variable {R : Type r} [Ring R]

def Rank.scalar (rk : Rank R) (x : R) : ℝ :=
  rk.mat (Matrix.of (fun (_ _ : Unit) => x))

open Filter Topology

/-- Sequential rank closure (equivalent to rank closure). -/
def Rank.Closed (rk : Rank R) (S : Set R) : Prop :=
  ∀ ⦃x : R⦄ (s : ℕ → R), (∀ j, s j ∈ S) → Tendsto (fun j => rk.scalar (s j - x)) atTop (𝓝 0) → x ∈ S

structure Plot (R : Type r) [Ring R] where
  Tame : ∀ {I : Type}, Budget I → (I → R) → Prop
  bit : ∀ {I : Type} {b : Budget I} {x : I → R},
    (∀ i, x i = 0 ∨ x i = 1) → Tame b x
  sub : ∀ {I : Type} {b : Budget I} {x y : I → R}, Tame b x → Tame b y → Tame b (x-y)
  mul : ∀ {I : Type} {b : Budget I} {x y : I → R}, Tame b x → Tame b y → Tame b (x*y)

  reindex : ∀ {I J : Type} {b : Budget I} {x : I → R} {c : Budget J} (r : J → I),
    (b.comp r).Le c → Tame b x → Tame c (fun j => x (r j))
  sum : ∀ {I : Type} {b : Budget I} {n : I → Type} [∀ i, Fintype (n i)] (x : ∀ i, n i → R),
    ScaledModerate b.v b.T (fun i => Fintype.card (n i)) →
    @Tame (Σ i, n i) (b.comp Sigma.fst) (fun ij => x ij.1 ij.2) →
    Tame b (fun i => ∑ j, x i j)
  prod : ∀ {I : Type} {b : Budget I} {n : I → ℕ} (x : ∀ i, Fin (n i) → R),
    Poly b.v (fun i => n i) →
    @Tame (Σ i, Fin (n i)) (b.comp Sigma.fst) (fun ij => x ij.1 ij.2) →
    Tame b (fun i => (List.ofFn (x i)).prod)

/--
Rank-completion for a log ring. We require this only with successive
difference bounds on elements. Allowing constant multiples or asking
for an explicit tail bound using the sum of ranks does not change the
property. When the scale is large we only ask for completion with decay
`exp(-Tj)`.
-/
def Complete (L : Plot R) (rk : Rank R) : Prop :=
  ∀ {I : Type} {b : Budget I} {x : I × ℕ → R},
    L.Tame b.bump x →
    (∀ i j, rk.scalar (x (i, j+1) - x (i, j)) ≤ Real.exp (-scale (b.T i) * j)) →
    ∃ y, L.Tame b y ∧ ∀ i, Tendsto (fun j => rk.scalar (x (i, j) - y i)) atTop (𝓝 0)

/-- Good matrix family. -/
structure Plot.Good (L : Plot R) (b : Budget I) {m n : I → Shape}
    (x : MF (fun _ : I => R) m n) : Prop where
  row : b.Fits m
  col : b.Fits n
  tame : L.Tame (b.comp (fun ij : (Σ i, m i × n i) => ij.1))
    (fun ij => x ij.1 ij.2.1 ij.2.2)

end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
