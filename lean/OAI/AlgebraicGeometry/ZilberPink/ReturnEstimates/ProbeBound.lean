module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Detection
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.PolynomialCost

/-! Algebraic case of Lit. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard

theorem lamp :
    ∀ᵂ M, ∀ {v : ★ ℝ}, Huge v → ∀ {i : Ix}, StdArity i →
      ∀ {a : Space i}, FreeAt (.low v) a → Pays (.poly v) a → Lit v a := by
  eventually M =>
  have := ‡book
  intro v hv i hi a free pay T low _ p hp
  have size : ☆(OAI.NumberTheory.Transcendence.Arith.IntMvSize T T p) := by
    transfer [hp]
    exact ⟨hp.2.1,fun j => (hp.2.2 j).trans (Real.exp_le_exp.mpr
      (sub_le_self _ (Nat.cast_nonneg _)))⟩
  have nz := free p ⟨_,_,low,low,by transfer [size]; exact size⟩
  have pc : ZPay (.poly v) p := ⟨_,_,low.poly,low.poly,by transfer [size]; exact size⟩
  have g := strongPoly hv
  have b := ‡MPay.eval g hi (‡ZPay.up g pc) pay
  have e : p.up.eval a = ☆(MvPolynomial.aeval a p) := by
    transfer; simp [MvPolynomial.eval_map]; rfl
  have ne : p.up.eval a ≠ 0 := by rw [e]; transfer [hp,nz]; exact nz.resolve_right hp.1
  refine ⟨_,g.mix b.deg b.height (deg_nonneg _),(fits_lower b.fits ne).trans ?_⟩
  rw [e]; transfer; exact le_rfl

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
