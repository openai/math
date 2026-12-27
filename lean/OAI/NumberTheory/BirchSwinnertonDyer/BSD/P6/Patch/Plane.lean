module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Field
public import Mathlib.RingTheory.MvPowerSeries.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Edge.Below

/-!
# The two-direction drop lemma for the patch

See `Plane.drop`.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open MvPowerSeries

variable {R k K σ U ι : Type} [CommRing R] [Field k] [Field K] [Fintype ι]

/-- Hypotheses for drop: two pairs of evaluation tuples A, t; the center π kills
four distinct variables. `onto` and `both` are at the center with t muted, while
`reciprocity` is at the center without that muting. `relation` is needed over
fields only. -/
structure Plane (S : Screen (MvPowerSeries σ R) U) (π : MvPowerSeries σ R →+* k)
    (x y : Bool → σ) (f : Bool → MvPowerSeries σ R) (A t : Bool → ι → U)
    (b : Bool → ι → k) : Prop where
  distinct : Function.Injective (Sum.elim x y)
  centerX : ∀ i, π (X (x i)) = 0
  centerY : ∀ i, π (X (y i)) = 0
  congr : ∀ i, f i - X (y i) ∈ Ideal.span (Set.range (fun j => X (x j)))
  relation : ∀ {F : Type} [Field F] (φ : MvPowerSeries σ R →+* F)
    (z : U → F), (S.map φ).Accepts z → ∀ i,
      φ (f i) • (z ∘ t i) = φ (X (x i)) • (z ∘ A i)
  reciprocity : ∀ z : U → k, (S.map π).Accepts z →
    (b false ⬝ᵥ (z ∘ t false) = 0 ↔ b true ⬝ᵥ (z ∘ t true) = 0)
  onto : ∀ i v, ∃ z : U → k,
    (S.map π).Accepts z ∧ (∀ j, z ∘ t j = 0) ∧ z ∘ A i = v
  both : ∀ v : Bool → k, ∃ z : U → k,
    (S.map π).Accepts z ∧ (∀ j, z ∘ t j = 0) ∧ ∀ i, b i ⬝ᵥ (z ∘ A i) = v i

theorem Plane.drop {S : Screen (MvPowerSeries σ R) U} {π : MvPowerSeries σ R →+* k}
    {x y : Bool → σ} {f : Bool → MvPowerSeries σ R} {A t : Bool → ι → U}
    {b : Bool → ι → k}
    (h : Plane S π x y f A t b) (ψ : MvPowerSeries σ R →+* K)
    (hp : (RingHom.ker ψ).IsPrincipal) (hle : RingHom.ker ψ ≤ RingHom.ker π) :
    (S.map ψ).dim < ((S.map π).mute (Function.uncurry t)).dim := by
  exact Edge.below S π x y f A t b ψ h.distinct h.centerX h.centerY
    h.congr h.relation h.reciprocity h.onto h.both hp hle

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
