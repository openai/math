module

public import OAI.NumberTheory.BSD.C02.Model.Prism
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.C02.RingPrism

open RankCircuits

variable {p : Nat.Primes} (P : RingPrism p)

/-- One row at a given `k`-digit precision. We present its coefficients
directly in the ring; the lattice computations use a free presentation
as well. -/
structure Row (M : Type) [AddCommGroup M] [Module P.R M] where
  k : ℕ
  y : M →ₗ[P.R] P.R

variable {M N : Type} [AddCommGroup M] [Module P.R M]
  [AddCommGroup N] [Module P.R N] {ι : Type}

def Row.pull {P : RingPrism p} {M N : Type} [AddCommGroup M] [Module P.R M]
    [AddCommGroup N] [Module P.R N]
    (r : P.Row M) (f : N →ₗ[P.R] M) : P.Row N :=
  ⟨r.k, r.y.comp f⟩

/-- Scalar rectangle ideal: k digits, depth n (in steps). -/
def gridBox (k n : ℕ) : Ideal P.R :=
  Ideal.span {(p.val : P.R) ^ k, P.u ^ n}

/-- Joint row kernel at discrete depths n (in steps). -/
def rowKer (r : ι → P.Row M) (n : ι → ℕ) : Submodule P.R M :=
  ⨅ i, Submodule.comap (r i).y (P.gridBox (r i).k (n i))

lemma mem_rowKer {r : ι → P.Row M} {n : ι → ℕ} {x : M} :
    x ∈ P.rowKer r n ↔ ∀ i, (r i).y x ∈ P.gridBox (r i).k (n i) :=
  Submodule.mem_iInf _

/-- Random rounding with common offset t ∈ [0,1). -/
def rnd (t h : ℝ) : ℕ := ⌊h / P.μ + t⌋₊

def snapKer (r : ι → P.Row M) (d : ι → ℝ) (t : ℝ) : Submodule P.R M :=
  P.rowKer r (fun i => P.rnd t (d i))

/-- Colength in valuation units at signed real depths
(nonpositive depths count as zero). -/
def col (r : ι → P.Row M) (d : ι → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, P.dlen ⊤ (P.snapKer r d t)

/-- Identity rows on all coordinates of a finite module. -/
def unitRows (k : ℕ) {X : Type} : X → P.Row (X → P.R) :=
  fun i => ⟨k, LinearMap.proj i⟩

def RowsBound (r : ι → P.Row M) (k : ℕ) : Prop :=
  ∀ i, (r i).k ≤ k

variable {X ι' : Type}

/-- Joint colength of first rows and second rows shifted by w (either sign);
includes all identity rows at depth w. -/
def col2 (k : ℕ)
    (r : ι → P.Row (X → P.R)) (d : ι → ℝ)
    (r' : ι' → P.Row (X → P.R)) (d' : ι' → ℝ)
    (w : ℝ) : ℝ :=
  P.col (Sum.elim r (Sum.elim r' (P.unitRows k)))
    (Sum.elim d (Sum.elim (fun j => d' j + w) (fun _ => w)))

def colG (k : ℕ)
    (r : ι → P.Row (X → P.R)) (d : ι → ℝ)
    (r' : ι' → P.Row (X → P.R)) (d' : ι' → ℝ)
    (w : ℝ) : ℝ :=
  P.col2 k r d r' d' w - P.col r' d' - (Nat.card X * (k : ℝ)) * w

lemma rowKer_elim (r : ι → P.Row M) (n : ι → ℕ) (r' : ι' → P.Row M) (n' : ι' → ℕ) :
    P.rowKer (Sum.elim r r') (Sum.elim n n') = P.rowKer r n ⊓ P.rowKer r' n' := by
  ext
  simp [mem_rowKer]

lemma rowKer_pull (r : ι → P.Row M) (n : ι → ℕ) (f : N →ₗ[P.R] M) :
    P.rowKer (fun i => (r i).pull f) n = (P.rowKer r n).comap f := by
  ext
  simp [mem_rowKer, Row.pull]

end OAI.NumberTheory.BSD.C02.RingPrism
