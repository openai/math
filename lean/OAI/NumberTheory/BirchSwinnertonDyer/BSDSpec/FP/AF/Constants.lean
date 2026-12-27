module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Bisect
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Algebraic.Integral

/-!
Individual simple roots and algebraic numbers as FP-approximable constants.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP

namespace AF

open Filter Topology

variable {α : Type} [Code α] {c d : ℝ} {f : ℝ → ℝ}

private lemma zero_pos_deriv (hf : AR (fun q : ℚ => f q))
    (hc : f c = 0) (h : HasDerivAt f d c) (hd : 0 < d) :
    AR (fun _ : α => c) := by
  obtain ⟨k, hk⟩ := exists_ulp_lt hd
  have he := eventually_nhdsWithin_iff.mp (h.tendsto_slope.eventually (lt_mem_nhds hk))
  obtain ⟨l, r, ⟨hl, hr⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  obtain ⟨a, ha, hac⟩ := exists_rat_btwn hl
  obtain ⟨b, hcb, hb⟩ := exists_rat_btwn hr
  refine bracketLinear (a := fun _ => a) (b := fun _ => b)
    ?_ ?_ (fun _ => ⟨hac.le, hcb.le⟩) (hf.comp .second) (.const k) ?_
  · with_reducible_and_instances fun_prop
  · with_reducible_and_instances fun_prop
  · intro x q h₁ h₂
    dsimp only
    rcases eq_or_ne (q:ℝ) c with e|e
    · exact ⟨_, le_rfl, by rw [e, hc, sub_self, zero_mul]⟩
    · have := hs (show ↑q ∈ Set.Ioo l r from ⟨ha.trans_le h₁, lt_of_le_of_lt h₂ hb⟩) e
      exact ⟨_, this.le, by simpa [hc] using (sub_smul_slope f c q).symm⟩

/-- At a simple zero, one can hardcode a sufficiently small rational bracket
and a sufficiently large (constant) number of bits of slack in the test.
No uniformity in the function or choice of zero. -/
lemma simpleZero (hf : AR (fun q : ℚ => f q))
    (hc : f c = 0) (h : HasDerivAt f d c) (hd : d ≠ 0) :
    AR (fun _ : α => c) := by
  rcases hd.lt_or_gt with hd | hd
  · exact zero_pos_deriv (f := -f) hf.neg (by simp [hc]) h.neg (neg_pos.mpr hd)
  · exact zero_pos_deriv hf hc h hd

open Polynomial in
lemma algebraicR (hc : IsAlgebraic ℚ c) : AR (fun _ : α => c) := by
  refine simpleZero (f := fun x => aeval x (minpoly ℚ c))
    ?_ (minpoly.aeval _ _) (Polynomial.hasDerivAt_aeval _ _) ?_
  · generalize minpoly ℚ c = p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact (hp.add hq).congr (by simp)
    | monomial n r =>
        simp_rw [aeval_monomial]
        change AR (fun q : ℚ => (r:ℝ) * (q:ℝ)^n)
        with_reducible_and_instances fun_prop
  · exact (minpoly.irreducible hc.isIntegral).separable.aeval_derivative_ne_zero
      (minpoly.aeval _ _)

open scoped ComplexConjugate in
lemma algebraicC {z : ℂ} (hz : IsAlgebraic ℚ z) : AC (fun _ : α => z) := by
  have hz' : IsAlgebraic ℚ (conj z) := hz.algHom (Complex.conjAe.toAlgHom.restrictScalars ℚ)
  have h2 : IsAlgebraic ℚ (2:ℂ) := by
    rw [← one_add_one_eq_two]
    exact isAlgebraic_one.add isAlgebraic_one
  have hI : IsAlgebraic ℚ Complex.I := IsAlgebraic.of_pow (n := 2) (by decide)
    (by rw [Complex.I_sq]; exact isAlgebraic_one.neg)
  have lift {c : ℝ} : IsAlgebraic ℚ (c:ℂ) → IsAlgebraic ℚ c :=
    (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
  change AC (fun _ : α => ⟨z.re, z.im⟩)
  refine mk (algebraicR (lift ?_)) (algebraicR (lift ?_))
  · rw [Complex.re_eq_add_conj, div_eq_mul_inv]
    exact (hz.add hz').mul h2.inv
  · rw [Complex.im_eq_sub_conj, div_eq_mul_inv]
    exact (hz.sub hz').mul (h2.mul hI).inv

end AF

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP
