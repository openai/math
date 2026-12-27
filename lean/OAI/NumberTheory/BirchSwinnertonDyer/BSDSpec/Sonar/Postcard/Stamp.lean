module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Common


set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Trace Abelian

/-! ## Sample quality -/

def m (g : ℕ) : ℕ := 2 * 16^g

def RangeOK (g : ℕ) (θ : ℚ) : Prop :=
  0 ≤ θ ∧ θ < 1 / (2 * (m g : ℚ))

variable {K : Type} [Field K] [NumberField K] (F : Frame K)

/-- Certificate for sample T outside S. At θ zero, just meeting
every conjugacy class in every test field. In general require enough
hits for every nonempty class union (could just test on single classes). -/
structure Cert (g : ℕ) (S T : Finset F.V) (θ : ℚ) : Prop where
  disjoint : Disjoint S T
  hits (L) (h : Family F S (2^m g) L)
    (C : Set Gal(L/K)) (hne : C.Nonempty) (hc : ∀ x ∈ C, ∀ y, IsConj x y → y ∈ C) :
    2 * θ * m g * (C.ncard / (Nat.card Gal(L/K) : ℚ)) * T.card <
      ({v : T | geo F L v ∈ C}.ncard : ℚ)

/-! ## Computation -/

def Precision (g : ℕ) {α : Type} (v : α → F.V) (h : ℕ) : Prop :=
  0 < h ∧ ∀ i (j : ℕ), 1 ≤ j → j ≤ 2 * 4^g →
    (1 + Real.sqrt (F.q (v i)) ^ j) ^ (2*g) < 2 ^ h

abbrev Probe (g h : ℕ) (L : Ext K) :=
  Gal(L/K) →* Matrix (Fin (2*g)) (Fin (2*g)) (ZMod (2^h))

/-- Comparing unnormalized ordinary counts, at geometric Frobenius. -/
def Fit (T : Finset F.V) (θ : ℚ) (y : T → ℕ) {g h : ℕ} {L : Ext K} (r : Probe g h L) : Prop :=
  ({v : T | (1 - r (geo F L v)).det ≠ y v}.ncard : ℚ) ≤ θ * T.card

structure Rebuild {g h : ℕ} {L : Ext K} (r : Probe g h L)
    (v : F.V) (P : Polynomial ℤ) : Prop where
  box : Box (2*g) (F.q v) P
  pure : ∀ z ∈ (toC P).roots, ‖z‖ = Real.sqrt (F.q v)
  counts (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 2 * 4^g) :
    ((toC P).roots.map (1 - · ^ j)).prod =
      ((1 - r (geo F L v) ^ j).det.val : ℂ)

/-- Given the observations y: pick precision, cover, representation
fitting modulo that precision (with error allowance), then
pure monic polynomials reproducing the count sequence recovered via
the fit. `post` as in `pick`. -/
def readGood (g : ℕ) (S T : Finset F.V) (θ : ℚ) (y : T → ℕ) {α : Type}
    (v : α → F.V) (post : (α → Polynomial ℤ) → Prop) : Prop :=
  pick (Precision F g v) fun h =>
  pick (Cover F S (matrixBound g (2^h))) fun L =>
  pick (fun r : Probe g h L => Fit F T θ y r) fun r =>
  pick (fun P => ∀ i, Rebuild F r (v i) (P i)) post

/-- `readGood` succeeds on every finite batch and gives correct
polynomials in the stated regime. -/
def StampResult : Prop :=
  ∀ g S T θ y (A : Points K), RangeOK g θ → Above F S 2 → Cert F g S T θ →
    A.IsAV → A.dim = g → Safe F S A → ErrOK F T θ y A →
  ∀ {α : Type} [Finite α] (v : α → F.V), (∀ i, v i ∉ S) →
  ∀ post, (∀ P, (∀ i, RightPoly F A (v i) (P i)) → post P) →
    readGood F g S T θ y v post

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
