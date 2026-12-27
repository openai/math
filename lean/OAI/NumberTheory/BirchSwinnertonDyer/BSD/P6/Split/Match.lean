module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.TateAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Dirichlet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.AtomicLog
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.API

/-!
# The Dirichlet sample formulas

In terms of the familiar punctured L-functions.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
open Common P4 P5 Interpolation P3.Potential Real _root_.CategoryTheory CategoryTheory MeasureTheory

/-- Riemann zeta (false) or Dirichlet beta (true). -/
def dirichlet (d : Bool) : ℂ → ℂ :=
  if d then DirichletCharacter.LFunction chi else riemannZeta

/-- Same, deleting Euler factors. -/
def deleted (d : Bool) (S : Finset Nat.Primes) (s : ℂ) : ℂ :=
  (∏ p ∈ S, (1 - (if d then (ZMod.χ₄ p.val : ℂ) else 1) * (p.val : ℂ)^(-s))) * dirichlet d s

variable (d : Bool) (S : Finset Nat.Primes)

open Polynomial in
private lemma poly (p : Nat.Primes) :
    ((Y d).euler p).reverse =
    1 - C ((if d then (ZMod.χ₄ p.val : ℂ) else 1) / p.val) * X := by
  cases d
  · change ((GS.Gm ℚ).euler p).reverse = 1 - C (1 / (p.val:ℂ)) * X
    rw [GS.euler_Gm, Euler.reverse_X_sub_C, one_div]
    rfl
  · exact gaussian_reverse p

open Polynomial in
private lemma deleted_DS (z : ℂ) :
    deleted d S (1+z) = (Y d).euler.DS S z * dirichlet d (1+z) := by
  rw [deleted, Euler.DS]
  refine congrArg (· * _) (Finset.prod_congr rfl fun p _ => ?_)
  have hp : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [Euler.D, poly, Euler.q_natPrime, eval_sub, eval_one, eval_mul, eval_C, eval_X,
    neg_add, Complex.cpow_add _ _ hp, Complex.cpow_neg_one, div_eq_mul_inv, mul_assoc]

private lemma expnt : (Y d).exponent + 1 = 0 := by cases d <;> exact neg_add_cancel _

lemma deleted_eq {z : ℂ} (h : 0 < z.re) :
    deleted d S (1+z) = ((Y d).euler.without S).L z := by
  rw [deleted_DS, (Y d).good.L_without ((expnt d).trans_lt h)]
  congr 1
  cases d
  · exact (tate_L h).symm
  · exact (gaussian_L gaussian_reverse h).symm

private lemma mer : MeromorphicOn (fun z => deleted d S (1+z)) Set.univ := by
  have hm (s : ℂ) : MeromorphicAt (dirichlet d) s := by
    cases d
    · exact riemann_meromorphic s
    · exact ((DirichletCharacter.differentiable_LFunction chi_nontrivial).analyticAt _).meromorphicAt
  simp_rw [deleted_DS]
  exact fun z _ => ((Y d).euler.analyticAt_DS S z).meromorphicAt.mul
    ((hm _).comp_analyticAt (analyticAt_const.fun_add analyticAt_id))

open scoped ComplexOrder in
/-- The value formula, in rational-factor form. -/
theorem value_at (n : ℕ) (hn : tested d n) (hs : (Y d).Supports S) :
    ∃ b : ℚ, 0 < b ∧
      deleted d S (1+n) = (2 * (π:ℂ)) ^ (n+1) * b ∧
      ∀ p : Nat.Primes, padicValRat p b = (Y d).valuation n (splitLoop d n) S p := by
  obtain ⟨b, hb, hp, he⟩ := (value d n hn hs).witness
  refine ⟨b, hb, ?_, hp⟩
  have h : (0 : ℝ) < n := by exact_mod_cast hn.1
  have hL := ((Y d).good.without S).L_pos ((Y d).real.without S) ((expnt d).trans_lt h)
  rw [Complex.ofReal_natCast] at hL
  rw [deleted_eq d S (by simpa using h), ← Complex.norm_of_nonneg' hL.le, ← he, one_mul]
  push_cast
  rfl

private def twice (z : ℂ) : ℝ := 2 * log ‖deleted d S (1+z)‖

private lemma twice_realizes :
    Realizes (restore (Y d).euler (twice d S) S) (Y d).euler.L ((Y d).exponent + 1) := by
  refine ⟨atomic_restore ?_ _ _, ?_, (Y d).good.analyticOnNhd_L, fun _ h => (Y d).good.L_ne_zero h⟩
  · exact (atomicOn_log_norm (mer d S)).smul 2
  refine .of_eqOn (Chart.isOpen_half _) (fun z hz => ?_)
  change (Y d).exponent + 1 < z.re at hz
  rw [restore, twice, deleted_eq d S ((expnt d).symm.trans_lt hz),
    (Y d).good.L_without hz, norm_mul, log_mul
      (norm_ne_zero_iff.mpr ((Y d).good.DS_ne_zero (by linarith) S))
      (norm_ne_zero_iff.mpr ((Y d).good.L_ne_zero hz))]
  ring

/-- Dirichlet comparison for section potentials. -/
theorem matches_on (B : Basin) (hs : Guarded S)
    (X : Primary) (hx : Entry S X) (h : Nonempty (X.obj ≅ (Y d).coeff)) :
    sectionPotential B S hs X hx =ᵐ[volume] (fun z => 2 * log ‖deleted d S (1+z)‖) := by
  have hr := (Y d).restore_coeff B (here d hs) X h.some hx
  filter_upwards [hr.trans ((realizes d B hs).unique (twice_realizes d S))] with z he
  rw [restore, restore, twice] at he
  linarith

theorem first_even (q : Nat.Primes) (hq : q.val = 2) (hs : q ∉ S) :
    (Y false).valuation 1 (splitLoop false 1) (insert q S) q =
      -5 + ∑ p ∈ S, padicValRat 2 (1 - ((p.val:ℚ)^2)⁻¹) := by
  obtain ⟨b,hb,e,h⟩ := value_at false (insert q S) 1 ⟨zero_lt_one, odd_one⟩ trivial
  rw [deleted, Finset.prod_insert hs] at e
  let D (p : Nat.Primes) : ℚ := 1 - ((p.val:ℚ)^2)⁻¹
  have hval : b = (∏ p ∈ S, D p) / 2^5 := by
    apply Rat.cast_injective (α := ℂ)
    rw [← mul_right_inj' (show (2 * (π:ℂ)) ^ (1+1) ≠ 0 from
      pow_ne_zero _ (mul_ne_zero (by norm_num) (by exact_mod_cast pi_ne_zero))), ← e]
    norm_num [D, dirichlet, Complex.cpow_neg, riemannZeta_two, hq]
    ring
  rw [hval] at h hb
  have hn := (div_ne_zero_iff.mp hb.ne').1
  have hv (s : Finset Nat.Primes) (hs : ∏ p ∈ s, D p ≠ 0) :
      padicValRat 2 (∏ p ∈ s, D p) = ∑ p ∈ s, padicValRat 2 (D p) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp] at hs ⊢
      obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp hs
      rw [padicValRat.mul hf hg, ih hg, Finset.sum_insert hp]
  have htwo := padicValRat.self (p := 2) (by decide)
  norm_num only [Nat.cast_ofNat] at htwo
  rw [← h, hq, padicValRat.div hn (by norm_num), padicValRat.pow, htwo, hv S hn]
  dsimp [D]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
