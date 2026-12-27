module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Exponential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family

/-!
# Product rule: interface with the complex calculation

We start from a fixed auxiliary elliptic curve `C`. Products on it,
indexed by its own torsion, produce points of `E4`.
The rule gives complex multiplication data, correctness of coordinates,
and vanishing traces.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
open Common Cubic _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

def auxCurve (R : Type) [CommRing R] : WeierstrassCurve R := ⟨0,21,0,7,147⟩

open WeierstrassCurve in
lemma aux_discr (R : Type) [CommRing R] : (auxCurve R).Δ = -(2^18 * 7^3) := by
  unfold auxCurve Δ b₂ b₄ b₆ b₈
  ring

instance : (auxCurve ℚ).IsElliptic := ⟨by rw [aux_discr, isUnit_iff_ne_zero]; norm_num⟩

/-- The auxiliary curve, `y²=(x²+7)(x+21)`. -/
abbrev C := ec (auxCurve ℚ)

structure Marks (K : Type) [Field K] [Algebra ℚ K] where
  u : K
  eta : K
  root : u^2 + u + 2 = 0
  poly : eta^2 + eta + 2 = 0
  old : C.pts K
  fresh : C.pts K
  half : C.pts K
  ord_old : addOrderOf old = 2
  ord_fresh : addOrderOf fresh = 2
  ord_half : addOrderOf half = 4
  x_old : x old = 2*u+1
  x_fresh : x fresh = -(2*u+1)
  x_half : x half = (2*u+1)*(-(2*u^2)-1)

namespace Marks
variable {K : Type} [Field K] [Algebra ℚ K]

def ratio (M : Marks K) (P : C.pts K) : K :=
  (x (M.half + P) - x M.fresh) / (x (M.old + P) - x M.fresh)

variable (M : Marks K) (J : AddMonoid.End (C.pts K)) (l m : ℕ)
    [NeZero l] [NeZero m] (D D' : C.pts K)

/-- Product with `k` iterations of CM. -/
def s (k : ℕ) : K :=
  -∏ a : ZMod l, ∏ b : ZMod m, M.ratio ((J^k) (a.val • D + b.val • D'))

def t (k : ℕ) : K :=
  M.s J l m D D' k * (1 + M.s J l m D D' (k+1)) / 2

structure Bears (P : E4.pts K) : Prop where
  sq0 : M.t J l m D D' 0 ^ 2 = M.s J l m D D' 1
  sq1 : M.t J l m D D' 1 ^ 2 = M.s J l m D D' 2
  nonzero : P ≠ 0
  xval : x P = 2 / M.t J l m D D' 1
  yval : y P = 4 / (M.t J l m D D' 1 * M.t J l m D D' 0)

def TraceRule : Prop :=
  ∀ (ℓ : Nat.Primes) [NeZero ℓ.val] (n : ℕ) [NeZero n],
    2 < ℓ.val → ℓ.val % 4 ≠ 1 → (n = 1 ∨ n.Prime ∧ 2 < n) → ℓ.val.Coprime n →
    ∀ r : ZMod (ℓ.val+1) → C.pts K, (∀ i, addOrderOf (r i) = ℓ.val) →
      (∀ i j (k : ℕ), k • r i = r j → i = j) →
      ∀ R : C.pts K, addOrderOf R = n →
        ∃ f : ZMod (ℓ.val+1) → E4.pts K, (∀ i, M.Bears J ℓ.val n (r i) R (f i)) ∧ ∑ i, f i = 0

end Marks

def ProductRule : Prop :=
  ∃ M : Marks ℂ,
    (∀ v, C.expOver ℂ v = 0 → C.expOver ℂ (M.eta • v) = 0) ∧
    ∀ J : AddMonoid.End (C.pts ℂ),
      (∀ v, J (C.expOver ℂ v) = C.expOver ℂ (M.eta • v)) → M.TraceRule J

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
