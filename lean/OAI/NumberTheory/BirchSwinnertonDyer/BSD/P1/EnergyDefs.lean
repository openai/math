module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.SignedOrder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.HS


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open MeasureTheory Common
open scoped Matrix.Norms.Frobenius

/-- Real-valued signal, integrable and of bounded variation in each label. -/
structure BVSignal {J : Type*} (f : J → ℝ → ℝ) : Prop where
  integrable (g : J) : Integrable (f g)
  bv (g : J) : BoundedVariationOn (f g) Set.univ

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
variable (f h : Gal(K/ℚ) → ℝ → ℝ)

def spectralEnergy : ℝ :=
  (∑ r : Irr Gal(K/ℚ), ∑' y : ℝ, (mult r y : ℝ) * ‖fourier r f (center y)‖ ^ 2) / 2

/-- Equal packets: `P(f)=P(h)`. -/
def PacketEq : Prop :=
  ∀ (r : Irr Gal(K/ℚ)) (y : ℝ), mult r y ≠ 0 →
    fourier r f (center y) = fourier r h (center y)

lemma spectralEnergy_nonneg : 0 ≤ spectralEnergy K f :=
  div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (by norm_num)

variable {K f h}

lemma PacketEq.spectralEnergy_eq (he : PacketEq K f h) :
    spectralEnergy K f = spectralEnergy K h := by
  unfold spectralEnergy
  refine congrArg (· / 2) (Finset.sum_congr rfl (fun r _ ↦ tsum_congr fun y ↦ ?_))
  by_cases hy : mult r y = 0
  · simp [hy]
  · rw [he r y hy]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
