module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllMellin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.TwDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllTw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffQ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Dirichlet series, functional equation with omissions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Nat (Primes)
open Complex
open scoped Real

variable (E : EC ℚ)
local notation "τ" => (2 * π : ℂ)

/-- Remove the gamma factor, including at its poles. -/
theorem entireL_eq_xi (s : ℂ) :
    E.entireL s = τ ^ s / Gamma s * E.xi s := by
  refine congrFun (E.entireL_eq_of (f:=fun s => τ ^ s / Gamma s * E.xi s) ?_
    (fun _ hs => (E.L_eq_xi hs).symm)) s
  simp only [div_eq_mul_inv]
  have ht : τ ≠ 0 := by simp [Real.pi_ne_zero]
  exact (((differentiable_id (𝕜:=ℂ)).const_cpow (Or.inl ht)).mul
    differentiable_one_div_Gamma).mul E.differentiable_xi

theorem entireL_one :
    E.entireL 1 = τ * E.xi 1 := by
  rw [E.entireL_eq_xi,cpow_one,Gamma_one,div_one]

private lemma one_trivial (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 :=
  MulChar.one_apply ((ZMod.isUnit_iff_coprime n _).mpr (by simp))

theorem twS_empty_one : E.twS ∅ (fun _ => 1) = E.entireL 1 :=
  E.twS_eq (1 : DirichletCharacter ℂ 1) (by simp [one_trivial]) _
    (fun _ _ => E.entireL_differentiable.analyticAt _) (fun s hs => by
      rw [E.entireL_eq_L hs]
      simpa [one_trivial] using E.hasSum_an hs)

theorem pFactor_ne_zero {q : Primes} (hq : E.degree q = 2) (n : ℤ) :
    E.pFactor q n ≠ 0 := by
  rw [E.pFactor_eq]
  set t := (q.val:ℚ)^(-n - 1)
  simp [eulerPoly,detCoeff,hq]
  have ha : (E.ap q : ℚ)^2 < 4*q.val := by exact_mod_cast E.ap_sq_lt q
  intro he
  nlinarith [sq_nonneg (2*(q.val:ℚ)*t - E.ap q), congrArg ((q.val:ℚ)*·) he]

variable (S : Finset Primes)

/-- Completed function with Euler factors removed. -/
def capXi (s : ℂ) := E.xi s * ∏ q ∈ S, E.euler.D (ratPlace q) (s-1)

theorem differentiable_capXi : Differentiable ℂ (E.capXi S) := by
  refine E.differentiable_xi.mul ?_
  have hd (q : Primes) : Differentiable ℂ (E.euler.D (ratPlace q)) :=
    fun z => (E.euler.analyticAt_D _ z).differentiableAt
  fun_prop

theorem capXi_neg_nat (t : ℕ) :
    τ ^ (t+2) * E.capXi S (-t) =
      E.rootNumber * E.euler.L (t+1) * E.conductor ^ (t+1) * (t+1).factorial *
      (∏ q ∈ S, (E.pFactor q (-(t+1)) : ℂ)) := by
  rw [capXi, ←mul_assoc,E.xi_neg_nat]
  simp only [E.eulerCompatible.cast_pFactor,
    show ((-(t+1):ℤ):ℂ) = -t - 1 by push_cast; ring]

lemma hasProd_L {s : ℂ} (hs : 3/2 < s.re) :
    HasProd (fun q : Primes => (E.euler.D (ratPlace q) (s-1))⁻¹) (E.L s) := by
  obtain ⟨x,h,hp⟩ := E.euler_tw (1 : DirichletCharacter ℂ 1) hs
  rw [show E.L s = x from (E.hasSum_an hs).unique (by simpa [one_trivial] using h)]
  exact hp.congr_fun fun q => by rw [E.D_eq,cpow_neg,one_trivial,one_div]

theorem hasSum_capXi' (d : ℕ) [NeZero d] (h : ∀ q : Primes, q ∈ S ↔ q.val ∣ d)
    (s : ℂ) (hs : 3/2 < s.re) :
    HasSum (fun n : ℕ => (1 : DirichletCharacter ℂ d) n * E.an n / (n : ℂ)^s)
      (τ^s / Gamma s * E.capXi S s) := by
  rw [capXi,←mul_assoc,←E.L_eq_xi hs]
  obtain ⟨x,hx,hp⟩ := E.euler_tw (1 : DirichletCharacter ℂ d) hs
  convert hx using 1
  symm
  refine hp.unique (((E.hasProd_L hs).mul
    (hasProd_subtype_iff_mulIndicator.mp (S.hasProd _))).congr_fun fun q => ?_)
  have hu : IsUnit (q.val : ZMod d) ↔ q ∉ S := by
    rw [ZMod.isUnit_iff_coprime,q.prop.coprime_iff_not_dvd,h q]
  by_cases hq : q ∈ S
  · have hn : E.euler.D (ratPlace q) (s-1) ≠ 0 :=
      E.eulerCompatible.good.D_ne_zero (by simp; linarith) _
    rw [Set.mulIndicator_of_mem (show q ∈ (S : Set Primes) from hq), inv_mul_cancel₀ hn,
      MulChar.map_nonunit _ (by simp [hu,hq]), zero_div]
    simp [eulerPoly]
  rw [Set.mulIndicator_of_notMem (show q ∉ (S : Set Primes) from hq),mul_one,
    E.D_eq,cpow_neg,MulChar.one_apply (hu.mpr hq),one_div]

theorem hasSum_capXi (d : ℕ) [NeZero d] (h : ∀ q : Primes, q ∈ S ↔ q.val ∣ d)
    (s : ℂ) (hs : 2 < s.re) :
    HasSum (fun n : ℕ => (1 : DirichletCharacter ℂ d) n * E.an n / (n : ℂ)^s)
      (τ^s / Gamma s * E.capXi S s) :=
  E.hasSum_capXi' S d h s (by linarith)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
