module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.IntArc.KummerPeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Roots

/-!
# Variation of the arc primitive

A further consequence of the pole formula. We'll compare with
the variation of the division limit.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Hodge Module
open scoped BSD.LocalIntAlgebra

variable {p : Nat.Primes}

namespace GS.IntArc

variable {K : Base p} {M : GS (LocalInt K)} [M.IsSmooth]
  (e : M.CharPairing K)

variable (V : CRep ℚ_[p] (GalAbs K))
  (ι : M.intTate K →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] V)

variable [M.Separated] [M.FiniteType]

local notation "basis" => finBasis ℤ_[p] (M.intTate K)

/-- The arc scalars. -/
@[expose] def cpZeta (p : Nat.Primes) (n : ℕ) : CpInt p :=
  ⟨algebraMap _ _ (zeta p n),by
    have h := (zeta_primitive p n).pow_eq_one
    change ‖algebraMap _ (Cp p) _‖ ≤ 1
    rw [norm_algebraMap', ← pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one
      (pow_ne_zero n p.prop.ne_zero), ← norm_pow, h, norm_one,one_pow]⟩

lemma cpZeta_zero : cpZeta p 0 = 1 := Subtype.ext (by simp [cpZeta])

variable {r : ℕ → M.IntArc K}

omit [M.Separated] [M.FiniteType] in
lemma varies_coef (hr : ∀ n, (r n).x = cpZeta p n • (r 0).x) (m) :
    RootVaries (fun n => (r n).coef e m * BDR.t p) := by
  let x n := (r n).numerator e m
  let y n := algebraMap _ (BDRPlus p) (x n)
  refine ⟨fun n => algebraMap _ _ (y n), ⟨?_,?_⟩,?_⟩
  · simp only [y, ← IsScalarTower.algebraMap_apply]
    exact ⟨_, fun n => ACris.norm_jet 2 _⟩
  · intro n
    rw [Jet.θ_algebraMap,Jet.θ_algebraMap]
    simp only [y, ← ACris.θ_val]
    exact congrArg Subtype.val (numerator_θ_smul e (hr n) m)
  · intro n
    exact ⟨y n, by dsimp only; rw [coef_mul_t]; exact (IsScalarTower.algebraMap_apply ..).symm,rfl⟩

lemma varies_period (hr : ∀ n, (r n).x = cpZeta p n • (r 0).x) (q : LogRow K V) :
    RootVaries (fun n => q.per ((r n).period e V ι)) := by
  simp only [period_eq,map_sum,map_smul,smul_eq_mul]
  refine RootVaries.sum fun j _ => ?_
  let x := q.per (Periods.pure p V (ι (basis j)))
  have hx : x / BDR.t p ∈ BDR.plus p := by
    simpa using! (BDR.mem_fil _ _).mp (q.fil_pure (ι (basis j)))
  simpa only [mul_assoc,mul_div_cancel₀ _ (BDR.t_ne_zero p)] using
    (varies_coef e hr ((basis).coord j)).mul_const hx

end GS.IntArc
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
