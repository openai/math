module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Log

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Direct
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Instance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TracePlusTate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.FrameQ
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Mild
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Shift

/-!
# Logarithms for AVs and their projected factors over ℚ
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open Common BSDSpec.Trace Filter Sums CategoryTheory
open scoped TensorProduct

private lemma mild
    {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {V : Rho (GalAbs ℚ)}
    {E : IntermediateField ℚ ℂ}
    (h : IsPure (standard ℚ) ℓ E 1 V)
    {c : FPlace ℚ → ℂ}
    (hc : ∀ᶠ v in cofinite, c v = V.char v.arithFrob) :
    Mild (aggregate FPlace.q c) (1/2) := by
  have : NumberField E := { to_charZero := inferInstance, to_finiteDimensional := h.finite }
  obtain ⟨T,r,hw,_,hr⟩ := h.quality.exists_run (fun n ↦ h.excludes n (by omega)) (.id ℂ)
  rw [Nat.cast_one] at hw
  rw [← hw]
  exact r.mild.congr_eventually (aggregate_eventually
    ((hc.and hr).mono fun _ hv ↦ (hv.1.trans hv.2).symm))

private lemma log
    {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {V : Rho (GalAbs ℚ)}
    {E : IntermediateField ℚ ℂ}
    (h : IsPure (standard ℚ) ℓ E 1 V)
    {F : Euler (FPlace ℚ)} (g : F.Good (-1/2))
    (hc : ∀ᶠ v in cofinite, V.roots v.arithFrob = Log.raise F v) :
    ∃ f, IsLog F.L f := by
  have hc' : ∀ᶠ v in cofinite, (Log.raise F v).sum = V.char v.arithFrob := by
    filter_upwards [hc] with v hv
    rw [← hv, Rho.sum_roots]
  obtain ⟨f,hf⟩ := Log.single_mild (standard_goodQ ℚ) (by norm_num)
    (Log.valid_raise g) (mild h hc')
  exact ⟨_, Log.shift_raise g hf⟩

public theorem av_log_pf (A : AV ℚ) : ∃ f, IsLog A.euler.L f := by
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let := padicComplex ℓ
  apply log (A.pure_tateRep ℓ) A.eulerCompatible.good
  filter_upwards [A.eventually_goodAt, FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ)]
    with v hv h using A.roots_tateRep ℓ v hv h.symm

public theorem projected_log_pf (A : AV ℚ) (e : ℂ ⊗[ℤ] End A.toGS)
    (he : IsIdempotentElem e) :
    ∃ f, IsLog (A.projEuler e).L f := by
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let := padicComplex ℓ
  obtain ⟨E,h⟩ := A.pure_adj_projRep ℓ he
  apply log h (A.eulerCompatible.proj_good he)
  filter_upwards [A.eventually_goodAt, FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ)]
    with v hv h using A.roots_adj_projRep ℓ he v hv h.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
