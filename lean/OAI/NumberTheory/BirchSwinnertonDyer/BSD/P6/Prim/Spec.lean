module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Thetas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism.Quarter

/-!
# Specialization to the reference curve
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open scoped West
open Nat (Primes)

/-- Archimedean logs and Artin L-derivative. -/
public theorem deriv_formula (p : Primes) (hp : p.val ≠ 2)
    (ξ : GLabel p.val →* ℂ) (hξ : ξ ≠ 1) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → HasProd
        (fun v : {v // v ∉ rayS p} =>
          (1 - ξ (ray p v.val.arithFrob) / (v.val.q : ℂ)^s)⁻¹) (F s)) ∧
      F 0 = 0 ∧
      ∀ (u : Gauss ℤ), Mild u →
      ∀ a : Paint (4*p.val), gCast _ u = a.val.val →
        ∑ b : Paint (4*p.val),
          ξ (pour p b) * (2 * Real.log ‖qbarComplex (thetaQ u (badge b))‖ : ℂ) =
          ((gNorm u : ℂ) - (ξ (pour p a))⁻¹) * deriv F 0 := by
  exact Prism.deriv_formula_impl p hp ξ hξ

public theorem norm_entireL : ‖refE.entireL 1‖ = Omega / 4 := by
  exact Prism.norm_impl_ref

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
