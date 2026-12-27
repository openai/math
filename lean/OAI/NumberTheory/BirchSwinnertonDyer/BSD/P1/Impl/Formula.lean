module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FormulaTerms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.ArtinSigned
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.LogShift.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Right
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Precount.Heights
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr.Law

/-!
# Explicit formula specialization, including all primes
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Impl
open LogShift Common MeasureTheory Set
open scoped ComplexConjugate Real

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  (r : Irr Gal(K/ℚ)) {H : ℂ → ℂ}

theorem archLogDeriv_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (r : Irr Gal(K/ℚ)) (v : ℝ),
      r.d * (Real.log (2+|v|) / 2 - C) ≤ (archLogDeriv r (center v)).re := by
  obtain ⟨C,hC,h⟩ := archLD_lower
  refine ⟨C,hC,fun K _ _ _ r v => le_trans ?_ (h ..)⟩
  rw [← Nat.cast_add, r.artin.dPlus_add_dMinus, r.dim_artin]
  exact le_add_of_nonneg_left (div_nonneg r.artin.logConductor_nonneg (by norm_num))

theorem norm_archLogDeriv :
    ∃ C : ℝ, 0 < C ∧ ∀ v, ‖archLogDeriv r (center v)‖ ≤ C * Real.log (2+|v|) := by
  obtain ⟨C,hC,h⟩ := archLD_strip r.artin.dPlus r.artin.dMinus r.artin.logConductor
  exact ⟨C,hC,fun v => by simpa [archLogDeriv] using h (center v) (by norm_num)⟩

theorem continuous_archLogDeriv : Continuous (fun y => archLogDeriv r (center y)) := by
  have hc : Continuous center := by unfold center; fun_prop
  exact continuous_iff_continuousAt.mpr fun _ =>
    (archLD_analytic _ _ _ (by simp)).continuousAt.comp hc.continuousAt

theorem integrable_archLogDeriv (hh : Differentiable ℂ H)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ z, z.re ∈ Icc (-1) 2 → ‖H z‖ ≤ C / (1+|z.im|)^2) :
    Integrable (fun y => H (center y) * archLogDeriv r (center y)) := by
  exact int_center ⟨hh,hb⟩ (arch_mod ..)

variable [Places K]

private def idx : (FPlace ℚ × ℕ) ≃ (Nat.Primes × ℕ+) :=
  (Equiv.refl _).prodCongr Equiv.pnatEquivNat.symm

private lemma primeTerm_idx (j : FPlace ℚ × ℕ) :
    primeTerm r (idx j) = r.artin.euler.negDerivTerm j.1 j.2 := by
  obtain ⟨p,n⟩ := j
  funext s
  rw [primeTerm, Euler.negDerivTerm, Euler.q_cpow, ← Complex.exp_nat_mul,
    r.artin.euler_tr, r.expect_frobLaw_zpow]
  rw [zpow_natCast, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_comm (-s), mul_assoc _ _ (-s)]
  rfl

theorem integrable_primeTerm (hh : Differentiable ℂ H)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ z, z.re ∈ Icc (-1) 2 → ‖H z‖ ≤ C / (1+|z.im|)^2)
    (j : Nat.Primes × ℕ+) :
    Integrable (fun y => H (center y) * primeTerm r j (center y)) := by
  obtain ⟨i,rfl⟩ := idx.surjective j
  rw [primeTerm_idx]
  exact int_center ⟨hh,hb⟩ (negDerivTerm_mod r.artin.euler_good ..)

open scoped Classical in
theorem signedOrder_formula (hh : Differentiable ℂ H)
    (hs : ∀ z, H (1 - conj z) = conj (H z))
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ z, z.re ∈ Icc (-1) 2 → ‖H z‖ ≤ C / (1+|z.im|)^2) :
    HasSum (fun j => (∫ y, H (center y) * primeTerm r j (center y)).re / π)
      ((if r = 1 then (H 0 + H 1).re else 0) +
        (∫ y, H (center y) * archLogDeriv r (center y)).re / π -
        (∑' s, (signedOrder r s : ℂ) * H s).re) := by
  -- A common budget for all the types; thus the heights can also be taken common.
  let e (i : Irr Gal(K/ℚ)) := Classical.choice (Precount.exists_expression i.artin)
  have hl := MFunc.Light.sum Finset.univ (fun i => Precount.light (e i))
  have hm : (xi r.artin / MFunc.poleFactor r.artin.invDim).mass ≤ ∑ i, Precount.budget (e i) := by
    refine (Precount.mass_le (e r)).trans ?_
    exact Finset.single_le_sum (f := fun i => Precount.budget (e i))
      (fun _ _ _ => Nat.zero_le _) (Finset.mem_univ r)
  have he := explicit _ _ _ _ (xi_had r.artin) (xi_fe _) r.artin.euler_good
    (fun _ hs => MFunc.right_ld r.artin.euler_good (xi_right _) hs)
    (Precount.bound _) hl hm ⟨hh,hb⟩ hs
  have hc : (r.artin.invDim : ℝ) * (H 0 + H 1).re =
      if r = 1 then (H 0 + H 1).re else 0 := by
    rw [r.invDim_artin]; split <;> simp
  rw [hc] at he
  apply idx.hasSum_iff.mp
  simp_rw [Function.comp_def, primeTerm_idx, signedOrder_eq]
  exact he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Impl
