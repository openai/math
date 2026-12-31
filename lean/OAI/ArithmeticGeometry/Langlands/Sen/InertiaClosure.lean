module

public import OAI.ArithmeticGeometry.Langlands.Sen.InertiaAPI
public import OAI.NumberTheory.Langlands.LocalRamificationLaw.Ramification
import OAI.ArithmeticGeometry.Langlands.Sen.Ice.Base.Shift
import OAI.ArithmeticGeometry.Langlands.Sen.Ice.Scale
import OAI.ArithmeticGeometry.Langlands.Sen.Ice.Descent
import OAI.NumberTheory.Langlands.Ram.EndField
import OAI.ArithmeticGeometry.Langlands.Sen.AxClosure

/-! # The finite inertia criterion (over local ramification theorem) -/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Sen

open NumberTheory.Langlands

namespace Ice

open Ram

private lemma trace_bound
    (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    [Algebra K L] [NormSMulClass K L]
    {x : L} {s t : ℝ}
    (hx : Deep p x s) (ht : Shallow p (Algebra.trace K L x) t) :
    traceLoss K L ≤ ramIndex K L * absRamIndex K * (t - s) := by
  let := compNormedAlgebra ℚ_[p] K L
  have hn : x ≠ 0 := fun h => ht.ne_zero (by rw [h,map_zero])
  have pk : 0 < (absRamIndex K : ℝ) := by exact_mod_cast absRamIndex_pos K
  have pl : 0 < (absRamIndex L : ℝ) := by exact_mod_cast absRamIndex_pos L
  rw [(depth_ord p hn).deep_iff, le_div_iff₀ pl, ← absRamIndex_mul K, Nat.cast_mul] at hx
  have h := (div_le_iff₀ pk).mp ((depth_ord p ht.ne_zero).shallow_iff.mp ht)
  have hd := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (ramIndex K L))
  have tr := (Int.cast_le (R := ℝ)).mpr (ordInt_le_trace K L ht.ne_zero)
  push_cast at tr
  linarith

attribute [local instance] axAPI

private def fuel [LocalRamificationLaw] (p : ℕ) [Fact p.Prime] : Fuel p where
  Field := Base
  exists_field := Base.exists_field
  high := Base.high
  ignite F _ hn c := F.ignite c hn
  heat F _ hn c := F.heat c hn
  last := Base.last
  bound D a ha ha' := by
    obtain ⟨N,hN⟩ := exists_nat_gt (2 * (2 - min D 0) / a)
    refine ⟨N+1,?_⟩
    intro n hn H F c near g hg hc
    have npos : 0 < n := by omega
    obtain ⟨_,⟨σ,hσ,rfl⟩,ng⟩ := F.detect c ha ha' npos g hg hc
    obtain ⟨L,_,_,eq,dv⟩ := Base.cut (c.chi.comp F.map)
    obtain ⟨x,hx,ht⟩ := F.trace_low c near g hc L eq (by simpa using dv)
    let := F.alg
    have h := trace_bound F.K L hx ht
    have t : 2 * (n - (n + min D 0 - 2)) < n * a := by
      have t := (div_lt_iff₀ ha).mp (hN.trans (by exact_mod_cast hn : (N:ℝ) < n))
      linarith
    have e : upperSize F.K L (absRamIndex F.K * (n*a)) = 1 := by
      apply upperSize_high
      have pL : 0 < (ramIndex F.K L : ℝ) := by exact_mod_cast ramIndex_pos F.K L
      have := mul_lt_mul_of_pos_left t (mul_pos pL F.index_pos)
      linarith
    rw [← relIndex_fixing_upper, Subgroup.relIndex_eq_one, eq] at e
    exact ng (e hσ)

end Ice

public theorem inertiaAPI [LocalRamificationLaw] : InertiaAPI :=
  @Ice.proof axAPI Ice.fuel

end OAI.ArithmeticGeometry.Langlands.Sen
