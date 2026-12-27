module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous.Core

/-!
# Both density estimates on one set of conductors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous
open Common Filter BSDSpec.P8.Simultaneous
open Nat (Primes)

/-- For the carrier of one AV over ℚ, simultaneous stability and Sha
vanishing in all layers on a Chebotarev set; counted both unrestricted
and with splitting, with the explicit support and error bounds. -/
theorem abundance (Z : AV ℚ) :
    ∃ S, Abundant Z.dim (carrier Z).rank S ∧
      ∀ᶠ p in cofinite, ∀ q ∈ S p, Fortified (carrier Z) p q := by
  let E := carrier Z
  let S (p : Primes) := Classical.epsilon (Calibration E p)
  have he : ∀ᶠ p in cofinite, Calibration E p (S p) :=
    (carrier_thick Z).mono fun _ h => Classical.epsilon_spec (calibration h)
  refine ⟨S, ⟨?_, ?_⟩, he.mono fun _ h => h.safe⟩
  · obtain ⟨_, -, -, -, _, hr⟩ := Z.residual_counts ⊤ isOpen_univ inferInstance
    filter_upwards [he, primes_large E.rank, hr] with p hp hl hc
    exact ⟨hp.prog, hp.cheb, hp.plain hl hc.2.2⟩
  · intro J hJ
    obtain ⟨U₀, he₀, ho₀, hn₀⟩ := choose_normal J
    obtain ⟨U, hu, ho, hn, C, hr⟩ := Z.residual_counts U₀ ho₀ hn₀
    obtain ⟨H, hj, hfin, hg, hs⟩ := splitting J U (hu.trans he₀) ho hn
    refine ⟨H, hj, hfin, hg, (E.rank : ℝ) + C, ?_⟩
    filter_upwards [he, primes_large (U.index + E.rank + C), hr] with p hp hl hc
    exact hp.conditional U ho hn hs hl hc.2.1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous
