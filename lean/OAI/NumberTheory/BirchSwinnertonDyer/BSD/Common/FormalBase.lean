module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import Mathlib.RingTheory.AdicCompletion.Topology

/-!
# p-adic coefficient rings for formal exponentials
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Filter Topology

/-- A local p-adically complete and separated p-torsion-free ring. -/
class FormalBase (p : Nat.Primes) (R : Type) [CommRing R] : Prop where
  isLocal : IsLocalRing R
  complete : IsAdicComplete (Ideal.span {(p.val : R)}) R
  regular : IsRegular (p.val : R)

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem principal_localInt_eq_closedBall (a : LocalInt F) :
    (Ideal.span {a} : Set (LocalInt F)) = Metric.closedBall 0 ‖a.val‖ := by
  ext x
  rw [SetLike.mem_coe, Ideal.mem_span_singleton, Metric.mem_closedBall,
    Subtype.dist_eq, ZeroMemClass.coe_zero, dist_zero_right]
  constructor
  · rintro ⟨y,rfl⟩
    change ‖a.val * y.val‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) y.prop
  · intro hx
    by_cases h : a.val = 0
    · have : x = 0 := Subtype.ext (by simpa [h] using hx)
      rw [this]
      exact dvd_zero _
    refine ⟨⟨x.val / a.val, ?_⟩,Subtype.ext (mul_div_cancel₀ _ h).symm⟩
    change ‖_‖ ≤ 1
    rw [norm_div]
    exact div_le_one_of_le₀ hx (norm_nonneg _)

theorem isAdic_principal_localInt (a : LocalInt F) (h0 : a.val ≠ 0) (h1 : ‖a.val‖ < 1) :
    IsAdic (Ideal.span {a}) := by
  have hp := norm_pos_iff.mpr h0
  rw [isAdic_iff]
  simp_rw [Ideal.span_singleton_pow, principal_localInt_eq_closedBall]
  change (∀ n : ℕ, IsOpen (Metric.closedBall (0 : LocalInt F) ‖a.val ^ n‖)) ∧
    ∀ s ∈ 𝓝 (0 : LocalInt F), ∃ n : ℕ, Metric.closedBall 0 ‖a.val ^ n‖ ⊆ s
  simp_rw [norm_pow]
  refine ⟨fun n => IsUltrametricDist.isOpen_closedBall _ (pow_pos hp n).ne', ?_⟩
  intro s hs
  simpa using (Metric.nhds_basis_closedBall_pow hp h1).mem_iff.mp hs

variable [CompleteSpace F]

theorem isAdicComplete_principal_localInt (a : LocalInt F) (h0 : a.val ≠ 0) (h1 : ‖a.val‖ < 1) :
    IsAdicComplete (Ideal.span {a}) (LocalInt F) := by
  rw [(isAdic_principal_localInt a h0 h1).isAdicComplete_iff]
  have : IsClosed (localSubring F : Set F) := isClosed_le continuous_norm continuous_const
  exact ⟨IsClosed.completeSpace_coe,inferInstance⟩

theorem FormalBase.localInt [CharZero F] (p : Nat.Primes) (hp : ‖(p.val : F)‖ < 1) :
    FormalBase p (LocalInt F) where
  isLocal := inferInstance
  complete := isAdicComplete_principal_localInt _
    (by simp [p.property.ne_zero]) (by simpa)
  regular := isRegular_iff_ne_zero.mpr (by exact_mod_cast p.property.ne_zero)

instance (p : Nat.Primes) [CharZero F] [NormedAlgebra ℚ_[p] F] :
    FormalBase p (LocalInt F) := by
  apply FormalBase.localInt
  rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap']
  exact Padic.norm_p_lt_one

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
