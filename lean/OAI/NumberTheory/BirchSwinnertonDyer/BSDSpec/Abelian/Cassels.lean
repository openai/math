module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.BiLine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-!
# Specification: Cassels–Tate pairing

For Sha valued in ℚ/ℤ, via biextensions. We use frames over the
algebraic closure and Galois cochains (continuous for discrete
coefficients; inhomogeneous).

For the sign in the trace pairing, take the connecting map
to be the cochain differential and apply the polarization to the
second slot, as in Poonen–Stoll §3.1. With the crossed-product convention
`u_σ u_τ = z(σ, τ) u_{στ}`, the sum of local Brauer evaluations on the torsor
is the pairing value. Both comparisons with the classical definitions are informal.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

local notation "QZ" => AddCircle (1 : ℚ)

variable {K L : Type} [Field K] [Field L]
variable {A B : Points K}

abbrev Line.geom (M : Line A) :=
  M.E (algebraMap K (AlgebraicClosure K))

def Line.act (M : Line A) (σ : Galois K) : M.geom → M.geom :=
  M.map σ.toAlgHom.toRingHom (RingHom.ext σ.commutes)

namespace BiLine

abbrev Cochain (P : BiLine A B) := Galois K → Galois K → P.geom

variable (P : BiLine A B) (x : Galois K → A.geom) (y : Galois K → B.geom)

/-- Product of a frame l with a frame r, twisted by f.
Applies when the coordinates are l : (a,b), r : (c,d), f : (a-c,d).
The result is over (a,b+d). -/
def twist (f l r : P.geom) : P.geom :=
  (P.v _).add l ((P.h _).add f r)

/-- Equation for F : a lift of the "cup product" x × y to frames,
satisfying a closure condition to make twisted multiplication
associative. Used for 1-cocycles x and y. -/
structure IsClosed (F : P.Cochain) : Prop where
  continuous : IsLocallyConstant (Function.uncurry F)
  pt (σ τ) : P.pt (F σ τ) = (x σ, B.act σ (y τ))
  closure (σ τ ρ) :
    (P.h _).add (F (σ*τ) ρ) ((P.h _).neg (P.act σ (F τ ρ))) =
    (P.v _).add (F σ (τ*ρ)) ((P.v _).neg (F σ τ))

/-- Over L with chosen prolongation and restriction, t is a point
of the x-torsor, and a choice of frames at t realizes the indicated
factor set a^z. -/
def Gauge (F : P.Cochain)
    (i : K →+* L) (j : AlgebraicClosure K →+* AlgebraicClosure L)
    (hj : j.comp (algebraMap _ _) = (algebraMap L _).comp i)
    (r : Galois L → Galois K)
    (t : (A.bc i).geom) (a : Lˣ) (z : Galois L → Galois L → ℤ) : Prop :=
  (∀ σ c, j (r σ c) = σ (j c)) ∧
  (∀ σ, A.map j hj (x (r σ)) = t - (A.bc i).act σ t) ∧
  ∃ u : Galois L → (P.bc i).geom,
    IsLocallyConstant u ∧
    (∀ σ, (P.bc i).pt (u σ) = (t, B.map j hj (y (r σ)))) ∧
    ∀ σ τ, (P.bc i).twist (P.map j hj (F (r σ) (r τ))) (u σ) ((P.bc i).act σ (u τ)) =
      (Units.map (algebraMap L (AlgebraicClosure L)).toMonoidHom a ^ z σ τ) • u (σ * τ)

/-- Factor set for a cyclic algebra: a to the power of the carry for w
(differential of a lift to the rationals; we take `Quotient.out`). -/
def IsSymbol (F : P.Cochain) (i : K →+* L)
    (w : Galois L → QZ) (a : Lˣ) : Prop :=
  IsLocallyConstant w ∧ (∀ σ τ, w (σ * τ) = w σ + w τ) ∧
  ∃ j hj r t z, P.Gauge x y F i j hj r t a z ∧
    ∀ σ τ, (z σ τ : ℚ) =
      Quotient.out (w σ) + Quotient.out (w τ) - Quotient.out (w (σ * τ))

/-- Local invariant b: take symbol of the unramified character with
Frobenius value b, on a uniformizer. Arithmetic Frobenius. -/
def FiniteCharge (F : P.Cochain) {M : Type} [NontriviallyNormedField M]
    [IsUltrametricDist M] (i : K →+* M) (b : QZ) : Prop :=
  let N := spectralNorm M (AlgebraicClosure M)
  let q := Nat.card (IsLocalRing.ResidueField (integers M))
  ∃ w π, P.IsSymbol x y F i w π ∧
    (‖(π : M)‖ < 1 ∧ ∀ c : M, ‖c‖ < 1 → ‖c‖ ≤ ‖(π : M)‖) ∧
    (∀ σ : Galois M, (∀ c, N c ≤ 1 → N (σ c - c) < 1) → w σ = 0) ∧
    (∀ σ : Galois M, (∀ c, N c ≤ 1 → N (σ c - c ^ q) < 1) → w σ = b)

/-- Archimedean invariant b: take symbol on -1; b the value of the
character on conjugation at a real place, zero at a complex place. -/
def InfiniteCharge (F : P.Cochain) (i : K →+* L) (b : QZ) : Prop :=
  ∃ w, P.IsSymbol x y F i w (-1) ∧ (∃ σ, w σ = b) ∧ ∀ σ, σ ≠ 1 → w σ = b

variable [NumberField K]

/-- Local invariant at a place. -/
def Charge (F : P.Cochain) (C : Completions K) : PlaceIndex K → QZ → Prop
  | .inl v => P.FiniteCharge x y F (algebraMap K (C.finite v).F)
  | .inr v => P.InfiniteCharge x y F (algebraMap K (C.atPlace (.inr v)).F)

/-- The Cassels–Tate pairing: closed F exist, and for each,
the local charges exist, are unique, have finite support, and sum
to the pairing value. -/
def IsPairing (C : Completions K) (c : Sel A C ⊤ →+ Sel B C ⊤ →+ QZ) : Prop :=
  ∀ x y (hx : LocallySplit A C x) (hy : LocallySplit B C y),
    (∃ F, P.IsClosed x y F) ∧
    ∀ F, P.IsClosed x y F →
      ∃ w : PlaceIndex K → QZ,
        (∀ v b, P.Charge x y F C v b ↔ w v = b) ∧
        (Function.support w).Finite ∧
        ∑ᶠ v, w v = c (Sel.shaCl x hx) (Sel.shaCl y hy)

end BiLine

/-- The pairing exists and is unique. For a duality, every element
of its right kernel is divisible in Sha by every positive integer. -/
def CasselsOk : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A B : Points K), A.IsAV → B.IsAV →
    ∀ (P : BiLine A B) (C : Completions K),
      (∃! c, P.IsPairing C c) ∧
      (P.IsDuality → ∀ c, P.IsPairing C c →
        ∀ y, (∀ x, c x y = 0) → ∀ n : ℕ, 0 < n → ∃ z, n • z = y)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
