module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KFloor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LawPairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Basis
public import Mathlib.MeasureTheory.Group.Measure


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace AV

open BSDSpec.Conductor Filter Function CategoryTheory MeasureTheory

variable (E : AV ℚ)

/-- There is a nonsingular symmetric form on R compatible with adjoints. -/
@[expose] def Direction (P : Biext E.toGS E.toGS) (p : Nat.Primes) : Prop :=
  ∃ b : LinearMap.BilinForm (ZMod p.val) (E.ShortMW p.val),
    LinearMap.Nondegenerate b ∧
    (∀ x y, b x y = b y x) ∧
    ∀ u : E.Hom E, ∃ v : E.Hom E, P.IsAdjoint P u v ∧
      ∀ x y, b (Modn.map _ (u.onPts ℚ) x) y = b x (Modn.map _ (v.onPts ℚ) y)

/-- A Chebotarev condition giving stability of points and p-primary Sha
throughout the p-power tower. Within cyclotomic-trivial Frobenius (also
after imposing splitting in extensions of degree prime to p), its density
is at least (1 - rank / p) times the proportion with d = 0. -/
@[expose] def Thick (p : Nat.Primes) : Prop :=
  ∃ S : Set (GalAbs ℚ), IsClopen S ∧
    (∀ g, ∀ f ∈ S, g * f * g⁻¹ ∈ S) ∧
    (∀ f ∈ S, cycMod ℚ p.val f = 1) ∧
    (∀ q : Nat.Primes, E.GoodAt (ratPlace q) → p.val ∣ q.val - 1 →
      (ratPlace q).arithFrob ∈ S →
      ∀ n : ℕ, (∃ k : ℕ, n = p.val ^ k) → n ∣ q.val - 1 →
        ∀ [Places (K q n)], Surjective (E.extend ℚ (K q n)) ∧
          ∀ x : (E.bc (algebraMap ℚ (K q n))).Sha, p.val • x = 0 → x = 0) ∧
    ∀ [MeasurableSpace (GalAbs ℚ)] [BorelSpace (GalAbs ℚ)]
      (μ : Measure (GalAbs ℚ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
      (U : Subgroup (GalAbs ℚ)) [U.Normal], IsOpen (U : Set (GalAbs ℚ)) →
      (¬ p.val ∣ U.index) →
      let H := U ⊓ (cycMod ℚ p.val).ker
      let Γ := H.map (E.ρₙ p.val)
      (1 - (E.rank : ℝ) / p.val) *
        ((Nat.card {g : Γ // ∀ v, g.val v = v → v = 0} : ℝ) / Nat.card Γ) *
        μ.real H ≤ μ.real ((H : Set (GalAbs ℚ)) ∩ S)

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
