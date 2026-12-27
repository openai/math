module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile

/-- At a fixed level, energy is bounded in terms of exponential decay
data through order one. Applies with any positive rate. -/
theorem energy_le_decayNorm (F : Level) {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ p : Profile, p.AtLevel F → p.HasDecay a →
      p.energy ≤ C * p.decayNorm a 1 ^ 2 := by
  obtain ⟨C,hC,h⟩ := energy_le F
  refine ⟨C * (2/a)^2, by positivity, fun p hp hd ↦ ?_⟩
  have he := (hd.bound.mono le_rfl (hd.decay.monotone_norm zero_le_one)).integral_abs_bal_le ha
  rw [mul_comm] at he
  have := h p hp 1 ⟨zero_lt_one, le_rfl⟩ _ (hd.hasVariation ha) (by rw [mul_one]; exact he)
  simpa [mul_pow,← mul_assoc] using this

open Filter
open scoped Topology

lemma tendsto_energy_zero_of_decayNorm {ι : Type*} {l : Filter ι}
    {F : Level} {p : ι → Profile} {a : ℝ} (ha : 0 < a)
    (hp : ∀ᶠ i in l, (p i).AtLevel F)
    (hd : ∀ᶠ i in l, (p i).HasDecay a)
    (ht : Tendsto (fun i ↦ (p i).decayNorm a 1) l (𝓝 0)) :
    Tendsto (fun i ↦ (p i).energy) l (𝓝 0) := by
  obtain ⟨C,_,h⟩ := energy_le_decayNorm F ha
  have := (ht.pow 2).const_mul C
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at this
  exact squeeze_zero' (Eventually.of_forall fun i ↦ energy_nonneg _)
    ((hp.and hd).mono fun i hi ↦ h _ hi.1 hi.2) this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile
