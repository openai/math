module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.NOS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Factors

/-! Néron–Ogg–Shafarevich over number fields. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

variable {K : Type} [Field K] [NumberField K] [Places K]
variable (A : AV K) (v : FPlace K)


theorem goodAt_iff_inertia (ℓ : Nat.Primes) (hℓ : ℓ ≠ v.p) :
    A.GoodAt v ↔ v.inertia ≤ (A.ρV ℓ).ker := by
  refine ⟨fun h => A.unram_ρV v h ℓ hℓ, fun h => ?_⟩
  have hn : (ℓ.val : LocalRes v.Completion) ≠ 0 := by
    have := v.charP_localRes
    rw [Ne, CharP.cast_eq_zero_iff _ v.p, Nat.prime_dvd_prime_iff_eq v.p.prop ℓ.prop]
    exact fun he => hℓ (Subtype.ext he.symm)
  refine ((A.locAV v).good_iff ℓ hn).mpr fun g hg => ?_
  have he := h (show v.loc g ∈ v.inertia from ⟨g,hg,rfl⟩)
  rw [MonoidHom.mem_ker] at he ⊢
  apply LinearMap.ext
  intro y
  let e := A.resVp ℓ v.prolong
  obtain ⟨x,rfl⟩ := e.toLinearEquiv.surjective y
  exact (e.comm g x).symm.trans (congrArg _ (LinearMap.congr_fun he x))

theorem goodAt_iff_degree :
    A.GoodAt v ↔ (A.euler v).natDegree = 2 * A.dim := by
  obtain ⟨ℓ,hℓ⟩ := exists_ne v.p
  let := padicComplex ℓ
  rw [A.goodAt_iff_inertia v ℓ hℓ, A.eulerCompatible.eq_map_frobPoly v ℓ hℓ,
    Polynomial.natDegree_map, unram_iff_degree, GS.finrank_Vp]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
