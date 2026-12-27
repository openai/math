module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Funding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Exception
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PatchEll
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Prize


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open Filter

variable {p : Primes}

/-- Horizontal payment off the possible exception. (The implementation
in Prize has a stronger bound; here we pass on exactly what's needed.) -/
theorem horizontal_dividend {E : EC ℚ} {τ : Branch p} {v : Ideal (Λ p)} [v.IsPrime]
    (hh : v.height = 1) (hp : (p.val : Λ p) ∉ v)
    {S} {hs : E.Eligible p S} (_ : ¬ hs.Except τ v) :
    E.Dividend τ v := by
  exact horizontal_prize hh hp

private theorem vertical_dividend (E : EC ℚ) :
    ∀ᶠ p in cofinite, ∀ (τ : Branch p) (v : Ideal (Λ p)) [v.IsPrime], v.height = 1 →
      (p.val : Λ p) ∈ v → E.Dividend τ v := by
  exact vertical_prize E

private lemma no_toric {E : EC ℚ} (hg : E.degree p = 2) : ¬ E.PotToric p := by
  rintro ⟨ℓ,hℓ,bad⟩
  refine bad (Eventually.of_forall fun g => ?_)
  apply LinearMap.ext
  intro x
  change ((E.cof.act ℓ ((ratPlace p).loc g)).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])).mulVec x = x
  rw [(E.cof_unram_iff hℓ.symm).mpr hg ((ratPlace p).loc g) ⟨g,g.property,rfl⟩,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

/-- Large p: payment at all height-one primes. -/
theorem eventually_dividend (E : EC ℚ) :
    ∀ᶠ p in cofinite, ∀ (τ : Branch p) (v : Ideal (Λ p)) [v.IsPrime], v.height = 1 →
      E.Dividend τ v := by
  filter_upwards [E.degree_eventually, E.vertical_dividend] with p hg hv τ v _ hh
  by_cases hp : (p.val : Λ p) ∈ v
  · exact hv τ v hh hp
  · obtain ⟨_,hs⟩ := E.exists_eligible p
    exact horizontal_dividend hh hp (hs := hs) (fun e => no_toric hg e.1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
