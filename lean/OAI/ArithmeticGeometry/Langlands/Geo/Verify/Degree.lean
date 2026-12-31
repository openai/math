module

public import OAI.NumberTheory.Langlands.LocalFieldIntegers
public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
import OAI.NumberTheory.Langlands.ResidueGalSurjective

/-!
# Dictionary: checking degrees by the residue action alone
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Geo.Verify

open NumberTheory.Langlands

open IsLocalRing

/-- Computation of degree. Includes checks for arithmetic Frobenius (n = 1)
and inertia (n = 0). -/
theorem degree (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (g : AbsGal K) (n : ℕ) :
    AbsGal.degree K g = Multiplicative.ofAdd (n : ZHat) ↔
      ∀ x : AlgClosure K, ‖x‖ ≤ 1 → ‖g x - x ^ ((resCard K) ^ n)‖ < 1 := by
  rw [← (ZHat.frob_injective (resField K) (resField (AlgClosure K))).eq_iff,
    ← residueGal_eq_frob, ZHat.frob_natCast]
  have step (x : integers (AlgClosure K)) :
      residueGal K _ g (residue _ x) = (finiteFrob (resField K) _ ^ n) (residue _ x) ↔
        ‖g x - x.val ^ ((resCard K) ^ n)‖ < 1 := by
    rw [residueGal_residue, finiteFrob_pow_apply, ← map_pow,
      ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, integers.mem_maximalIdeal]
    simp [resCard]
  constructor
  · exact fun e x h => (step ⟨x, h⟩).mp (DFunLike.congr_fun e _)
  · refine fun h => AlgEquiv.ext fun y => ?_
    obtain ⟨x, rfl⟩ := residue_surjective y
    exact (step x).mpr (h _ x.property)

end OAI.ArithmeticGeometry.Langlands.Geo.Verify
