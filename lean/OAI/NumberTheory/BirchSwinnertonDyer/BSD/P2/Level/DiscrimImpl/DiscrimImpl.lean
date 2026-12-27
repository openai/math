module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Unram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Discrim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.DiscrimImpl

open NumberField Filter

theorem unram_iff_ramificationIdx {F : Level} (v : FPlace F) :
    F.Unram v.p ↔ v.ramificationIdx ℚ = 1 := by
  let i : F →ₐ[ℚ] AlgebraicClosure ℚ := F.toIntermediateField.val
  have he : F.res = (GalAbs.quotient i).toMonoidHom := by
    refine MonoidHom.ext fun g => AlgEquiv.ext fun x => i.injective ?_
    exact (F.coe_res g x).trans (GalAbs.quotient_apply i g x).symm
  rw [Unram, he]
  refine ((ratPlace v.p).inertia_le_ker_iff i).trans ?_
  obtain ⟨g,hg⟩ := FPlace.exists_smul_eq (v.below_rat.trans ((ratPlace v.p).below_over i).symm)
  rw [← hg, FPlace.ramificationIdx_smul]

theorem unram_iff_not_dvd_discr {F : Level} {p : Nat.Primes} :
    F.Unram p ↔ ¬ (p : ℤ) ∣ discr F := by
  rw [not_dvd_discr_iff_ramificationIdx]
  constructor
  · rintro h v rfl
    exact (unram_iff_ramificationIdx v).mp h
  · intro h
    obtain ⟨v, hv⟩ := FPlace.below_surjective ℚ F (ratPlace p)
    have he : v.p = p := v.below_rat.symm.trans hv
    rw [← he, unram_iff_ramificationIdx]
    exact h v he

theorem eventually_unram (F : Level) : ∀ᶠ p in cofinite, F.Unram p := by
  apply (show Set.Finite ((↑) ⁻¹' ((discr F).natAbs.primeFactors : Set ℕ) : Set Nat.Primes)
    from Finset.finite_toSet _ |>.preimage (Subtype.val_injective.injOn)).subset
  intro p hp
  have hp := not_not.mp (unram_iff_not_dvd_discr.not.mp hp)
  exact Nat.mem_primeFactors.mpr
    ⟨p.prop, by simpa using Int.natAbs_dvd_natAbs.mpr hp,
      Int.natAbs_ne_zero.mpr (discr_ne_zero _)⟩

theorem logRootDisc_le (F : Level) (S : Finset Nat.Primes) (h : ∀ p ∉ S, F.Unram p) :
    F.logRootDisc ≤ (∑ p ∈ S, Real.log (p : ℝ)) + Real.log (Module.finrank ℚ F) := by
  let d := Module.finrank ℚ F
  let m := ∏ p ∈ S, (p : ℕ)
  have hd : 0 < d := Module.finrank_pos
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm : 0 < m := Finset.prod_pos fun p _ => p.prop.pos
  have hle : |(discr F : ℝ)| ≤ ((d : ℝ) * m) ^ d := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_mul, ← Nat.cast_pow, Nat.cast_le]
    apply Nat.le_of_dvd (pow_pos (Nat.mul_pos hd hm) _)
    refine natAbs_discr_dvd_pow F m fun p hp => Finset.dvd_prod_of_mem _ ?_
    by_contra hn
    exact unram_iff_not_dvd_discr.mp (h p hn) hp
  apply (div_le_iff₀' hd').mpr
  apply (Real.log_le_log (abs_pos.mpr <| by exact_mod_cast discr_ne_zero F) hle).trans
  rw [Real.log_pow, Real.log_mul hd'.ne' (Nat.cast_pos.mpr hm).ne', add_comm]
  dsimp only [m]
  rw [Nat.cast_prod, Real.log_prod (by exact fun p _ => Nat.cast_ne_zero.mpr p.prop.ne_zero)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.DiscrimImpl
