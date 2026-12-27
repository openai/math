module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawPulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open _root_.CategoryTheory CategoryTheory
open P2 P3 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

open Common Topology
open scoped Common.Analytic

local notation "Ω" => AlgebraicClosure ℚ

variable {D : Type*} [Category* D] [Preadditive D] {C : Coeff}
  {W : Pole ⥤ D} {p : Nat.Primes} {s d : ℝ}

abbrev pin (p : Nat.Primes) (d : ℝ) := Pane.band (.finite p) 0 d

/-- Lift the stream to wires, matching prescribed local column. At x the
coordinate vector in the congruence must be transformed by the Galois
representative η x. -/
def Stream.Feeds
    (f : Stream C W ((pin p d).obj W) s) (Z : Pole)
    (η : PlaceOver (.finite p) → GalAbs ℚ)
    (ℓ : Nat.Primes) (n : ℕ) (w : C.ι → ZMod (ℓ.val ^ n)) : Prop :=
  ∃ wire, f.Lift Z ℓ n wire ∧
    ∀ (U : TopologicalSpace.Clopens (PlaceOver (.finite p))) (i : C.ι) (z : ℤ),
      (∀ x ∈ U, (((C.act ℓ (η x)).map (PadicInt.toZModPow n)).mulVec w) i = z) →
      Congruent (ℓ.val ^ n)
        (wire i ≫ (pin p d).read W Z ≫ (pin p d).mask W U)
        (z • (pin p d).mask W U)

variable {Y : GS ℚ} {a : BSD.Shape} {K : Type} [Field K] [Algebra ℚ K]

/-- Local column test. Boundary h. When a vector of this boundary has
endpoint very small at the fixed embedding e, its reduction must be w. -/
def TinySpec (M : OneMotive Y a) (e : Ω →ₐ[ℚ] K)
    (U : Set (Y.pts K)) (h : a → ℤ) (l : ℕ) (w : M.cof.ι → ZMod l) : Prop :=
  ∀ v : M.shape → ℤ, M.proj v = h → Y.mapPts e (M.endpoint l v) ∈ U →
    ∀ i, (v i : ZMod l) = w i

variable {R : Type*} [Ring R] {S : Subring R}

/-- Finite mill (fixed axis). Uniform at arbitrarily many sensors;
streams needn't be the same at each. -/
structure FinMill (C : Coeff) (L : Plot R) (W : Pole ⥤ RawOver S)
    (p : Nat.Primes) (η : PlaceOver (.finite p) → GalAbs ℚ)
    (d : ℝ) (spec : ∀ l : ℕ, (C.ι → ZMod l) → Prop) where
  c : ℝ
  pos : 0 < c
  stream (r : ℝ) (ℓ : Nat.Primes) (n : ℕ)
    (w : C.ι → ZMod (ℓ.val ^ n)) :
    Stream C W ((pin p d).obj W) (-r)
  feeds (r : ℝ) (ℓ : Nat.Primes) (n : ℕ) (w : C.ι → ZMod (ℓ.val ^ n))
      (hne : ℓ ≠ p)
      (hr : c * (1 + n * Real.log ℓ.val) ≤ r)
      (hs : spec (ℓ.val ^ n) w) :
    (stream r ℓ n w).Feeds (r • Pole.H) η ℓ n w
  good {I : Type} (budget : Budget I)
      (r : I → ℝ) (ℓ : I → Nat.Primes) (n : I → ℕ)
      (w : ∀ i, C.ι → ZMod ((ℓ i).val ^ n i))
      (a : I → C.ι) (t : I → ℝ)
      (ht : ScaledModerate budget.v budget.T (fun i => t i - -r i)) :
    L.GoodOver budget (fun i => (stream (r i) (ℓ i) (n i) (w i)).entry (a i) (t i))

/-- Mill existence target. -/
def HasFinitePulse (M : OneMotive Y a) (L : Plot R) (W : Pole ⥤ RawOver S) : Prop :=
  ∀ (p : Nat.Primes)
    (η : PlaceOver (.finite p) → GalAbs ℚ), Continuous η →
  ∀ (K : Type) [NontriviallyNormedField K] [Algebra ℚ K]
    [CompleteSpace K] [IsUltrametricDist K] [IsAlgClosed K]
    (e : Ω →ₐ[ℚ] K),
    (∀ ℓ : Nat.Primes, ℓ ≠ p → ‖(ℓ.val : K)‖ = 1) →
    (∀ x z, ‖e ((η x)⁻¹ z)‖ = x.val.abs z) →
  ∀ d : ℝ, 0 < d →
  ∀ U ∈ 𝓝 (0 : Y.pts K),
    ∃ V ∈ 𝓝 (0 : Y.pts K), ∀ h : a → ℤ,
      Y.extend ℚ K (M.points h) ∈ V →
        Nonempty (FinMill M.cof L W p η d (TinySpec M e U h))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
