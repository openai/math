module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog

/-!
# Logarithm at any finite local stage

Post-compose the p-adic logarithm with the reading coordinate, scaled by the chosen speed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur

open Common Function
open Nat (Primes)

variable (A : EC ℚ) (s : ℚ)
variable {K L : Type} [NontriviallyNormedField K] [LocalFld K]
  [NontriviallyNormedField L] [LocalFld L]

lemma allBounded (x : A.pts K) : x ∈ A.boundedOver K := by
  rw [GS.boundedOver, GS.bounded_eq_top_of_isAV]
  trivial

def stageLog : A.pts K →+ K :=
  s • ((A.readingOver K).toAddMonoidHom.comp ((A.padicLogOver K).comp
    ((AddMonoidHom.id _).codRestrict _ (allBounded A))))

lemma stageLog_apply (x : A.pts K) :
    stageLog A s x = s * A.readingOver K (A.padicLogOver K ⟨x,allBounded A x⟩) := by
  rw [← Rat.smul_def]
  rfl

lemma stage_log_generic {f : ℚ →+* K} {g : ℚ →+* L} (i : K →+* L) (hi : Continuous i)
    (e : i.comp f = g) (x : (A.bc f).bounded) (h : A.map i e x.val ∈ (A.bc g).bounded) :
    (A.bc g).padicLog ⟨_,h⟩ = A.lieMap i e ((A.bc f).padicLog x) := by
  subst g
  exact (A.bc f).padicLog_boundedBaseChange i hi x

lemma reading_map (i : K →ₐ[ℚ] L) (hi : Continuous i) (x : A.boundedOver K) :
    A.readingOver L (A.padicLogOver L ⟨A.mapPts i x.val, allBounded A _⟩) =
      i (A.readingOver K (A.padicLogOver K x)) := by
  let e := stage_log_generic A _ hi i.comp_algebraMap x (allBounded A _)
  exact (congrArg (A.readingOver L) e).trans (A.lieBasisOver_repr_lieMapOver ..)

lemma stageLog_map (i : K →ₐ[ℚ] L) (hi : Continuous i) (x : A.pts K) :
    stageLog A s (A.mapPts i x) = i (stageLog A s x) := by
  rw [stageLog_apply, stageLog_apply, map_mul, map_ratCast, ← reading_map A i hi]

variable (p : Primes) [NormedAlgebra ℚ_[p] K]

lemma stageLog_absorb (hs : s ≠ 0) (x : K) :
    ∃ n : ℕ, p.val^n • x ∈ (stageLog A s).range := by
  let b := A.lieBasisOver K A.readingBasis
  let v := (x / s) • b 0
  have hp : ‖(p.val : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨n,y,(hy : A.padicLogOver K y = _)⟩ :=
    ((A.bc _).eventually_exists_padicLog p hp v).exists
  refine ⟨n,y.val, ?_⟩
  rw [stageLog_apply, Subtype.coe_eta, hy, map_nsmul]
  have h : A.readingOver K (b 0) = 1 := (b.repr_self_apply 0 0).trans (_root_.ite_eq_left rfl)
  simp only [v, map_smul, h, smul_eq_mul, mul_one, nsmul_eq_mul]
  field_simp [show (s : K) ≠ 0 by exact_mod_cast hs]

lemma stageLog_stable (u : ℤ_[p]) {x : K} (hx : x ∈ (stageLog A s).range) :
    algebraMap ℚ_[p] K u * x ∈ (stageLog A s).range := by
  obtain ⟨y,rfl⟩ := hx
  let z := A.padicLogOver K ⟨y,allBounded A y⟩
  suffices algebraMap ℚ_[p] K u • z ∈ (A.padicLogOver K).range by
    obtain ⟨w,hw⟩ := this
    refine ⟨w.val,?_⟩
    rw [stageLog_apply, stageLog_apply, Subtype.coe_eta, hw, map_smul, smul_eq_mul]
    exact mul_left_comm ..
  induction u using PadicInt.denseRange_natCast.induction_on with
  | hp =>
    open scoped Analytic in
    have cl := (A.padicLogOver K).range.isClosed_of_isOpen
      (A.bc (algebraMap ℚ K)).isOpenMap_padicLog.isOpen_range
    open scoped Analytic in
    exact cl.preimage (((continuous_algebraMap ℚ_[p] K).comp continuous_subtype_val).smul
      continuous_const)
  | ih n =>
    rw [PadicInt.coe_natCast, map_natCast, Nat.cast_smul_eq_nsmul]
    exact nsmul_mem (show z ∈ (A.padicLogOver K).range from ⟨_,rfl⟩) n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
