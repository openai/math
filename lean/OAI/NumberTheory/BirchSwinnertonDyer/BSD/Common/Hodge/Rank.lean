module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Positive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiLocal

/-!
# Size of H¹ and positive exponential isomorphism
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
open Module Function

variable {p : Nat.Primes} {K : Base p} {V : CRep ℚ_[p] (GalAbs K)}
  [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]

lemma same_size_H1_DR (hv : IsDR K V) (h : V.invariants = ⊥)
    (h' : (V.tateDual p).invariants = ⊥) :
    Nonempty (V.H1 ≃ₗ[ℚ_[p]] DR K V) := by
    have := V.finite_H1_Qp
    refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
    have hv' : finrank K (DR K V) = finrank ℚ_[p] V := hv.finrank_eq
    rw [V.euler_Qp, h, h', ← finrank_mul_finrank ℚ_[p] K (DR K V), hv']
    simp

lemma bkExp_bijective_pos (hv : IsDR K V) (h : NoCrisFixed K V)
    (h' : (V.tateDual p).invariants = ⊥) {lo hi : ℤ}
    (w : Weights K V lo hi) (hp : 0 < lo) :
    Bijective (bkExp K V) := by
  obtain ⟨e⟩ := same_size_H1_DR hv h.invariants h'
  let f := ((LinearEquiv.ofBijective _ (w.mk_bijective hp)).restrictScalars ℚ_[p])
  let g := e.toLinearMap.comp ((bkExp K V).comp f.toLinearMap)
  have s : Surjective g := LinearMap.surjective_of_injective
    (show Injective g from e.injective.comp (h.bkExp_injective.comp f.injective))
  refine ⟨h.bkExp_injective, fun y => ?_⟩
  obtain ⟨x,hx⟩ := s (e y)
  exact ⟨f x,e.injective hx⟩

lemma bkExp_bijective (hv : IsDR K V) {hi : ℤ} (w : Weights K V 2 hi) (h : NoCrisFixed K V) :
    Bijective (bkExp K V) :=
  bkExp_bijective_pos hv h (w.tateDual_noCrisFixed hv).invariants w (by decide)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
