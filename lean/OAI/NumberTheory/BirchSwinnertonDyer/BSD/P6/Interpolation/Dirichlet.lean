module

public import Mathlib.Analysis.Meromorphic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Seed
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.AtomicLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Split and Gaussian Euler products
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set


open Common P5 P3.Potential MeasureTheory Complex

theorem tate_L {z : ℂ} (hz : 0 < z.re) :
    SampleSeed.tate.euler.L z = riemannZeta (1+z) :=
  L_eq_riemannZeta (fun p => GS.euler_Gm (K := ℚ) p) hz

def chi : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)


lemma chi_apply (x : ZMod 4) : chi x = ZMod.χ₄ x := rfl

theorem chi_nontrivial : chi ≠ 1 := by
  intro h
  have := chi_apply (-1)
  rw [h, show ZMod.χ₄ (-1) = -1 from by decide] at this
  rw [MulChar.one_apply isUnit_one.neg] at this
  norm_num at this

open Polynomial in
theorem gaussian_L {E : Euler Nat.Primes}
    (h : ∀ p : Nat.Primes, (E p).reverse = 1 - C ((ZMod.χ₄ p.val : ℂ) / p.val) * X)
    {z : ℂ} (hz : 0 < z.re) :
    E.L z = DirichletCharacter.LFunction chi (1+z) := by
  have h1 : 1 < (1+z).re := by simpa
  rw [DirichletCharacter.LFunction_eq_LSeries _ h1,
    ← DirichletCharacter.LSeries_eulerProduct_tprod _ h1]
  apply tprod_congr
  intro p
  have hp : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [Euler.D, Euler.q_natPrime, h, eval_sub, eval_one, eval_mul, eval_C, eval_X,
    chi_apply, neg_add, cpow_add _ _ hp, cpow_neg_one, div_eq_mul_inv, mul_assoc]

theorem riemann_meromorphic (s : ℂ) : MeromorphicAt riemannZeta s := by
  rcases eq_or_ne s 1 with rfl | h
  · have h : MeromorphicAt completedRiemannZeta 1 := by
      rw [funext completedRiemannZeta_eq]
      have h1 : MeromorphicAt (fun _ : ℂ => (1:ℂ)) 1 := analyticAt_const.meromorphicAt
      have hi : MeromorphicAt (fun z : ℂ => z) 1 := analyticAt_id.meromorphicAt
      exact (((differentiable_completedZeta₀.analyticAt _).meromorphicAt).fun_sub
        (h1.fun_div hi)).fun_sub (h1.fun_div (h1.fun_sub hi))
    refine (h.fun_mul (differentiable_Gammaℝ_inv.analyticAt _).meromorphicAt).congr ?_
    filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds (one_ne_zero (α := ℂ)))] with z hz
    rw [riemannZeta_def_of_ne_zero hz,div_eq_mul_inv]
  · exact (analyticOn_riemannZeta _ h).meromorphicAt

theorem realizes_meromorphic {P : ℂ → ℝ} {f g : ℂ → ℂ} {σ : ℝ}
    (h : Realizes P f σ) (hm : MeromorphicOn g univ) (he : EqOn f g {z | σ < z.re}) :
    P =ᵐ[volume] fun z => Real.log ‖g z‖ :=
  let ht := h.transfer he
  ht.unique ⟨atomicOn_log_norm hm, .refl _ _, ht.analytic, ht.nonzero⟩

theorem realizes_zeta {P : ℂ → ℝ}
    (h : Realizes P (GS.Gm ℚ).euler.L 0) :
    P =ᵐ[volume] fun z => Real.log ‖riemannZeta (1+z)‖ :=
  realizes_meromorphic h (fun _ _ => (riemann_meromorphic _).comp_analyticAt
    (analyticAt_const.fun_add analyticAt_id)) (fun _ hz => tate_L hz)

open Polynomial in
theorem realizes_gaussian {P : ℂ → ℝ} {E : Euler Nat.Primes}
    (he : ∀ p : Nat.Primes, (E p).reverse = 1 - C ((ZMod.χ₄ p.val : ℂ) / p.val) * X)
    (h : Realizes P E.L 0) :
    P =ᵐ[volume] fun z => Real.log ‖DirichletCharacter.LFunction chi (1+z)‖ :=
  realizes_meromorphic h (fun _ _ =>
    (((DirichletCharacter.differentiable_LFunction chi_nontrivial).analyticAt _).comp
      (analyticAt_const.fun_add analyticAt_id)).meromorphicAt)
    (fun _ hz => gaussian_L he hz)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
