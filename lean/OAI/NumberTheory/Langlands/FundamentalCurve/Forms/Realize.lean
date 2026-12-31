module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Harmonic

/-! # Form symbols as sections -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory TensorProduct

variable {k : Type} [Field k] [Points k] {R S : CommAlgCat.{0} k}
variable {d : Deco R} {d' : Deco S} {f : R ⟶ S}

/-- Symbol as a section. -/
def Symbol.realize : Symbol d →+ d.O :=
  Expr.realize.toAddMonoidHom.comp (TensorProduct.mk _ _ _ 1).toAddMonoidHom

lemma Symbol.realize_eq (x : Symbol d) : realize x = Expr.realize (1 ⊗ₜ[ℚ] x) := rfl

variable [HaveOmega k]

lemma Deco.Hom.omap_symbol (h : d.Hom d' f) (x : Symbol d) :
    h.omap (Symbol.realize x) = Symbol.realize (Symbol.map h x) := by
  rw [Symbol.realize_eq, omap_realize, Expr.map_tmul, map_one]; rfl

lemma Symbol.realize_i (x : Symbol d) :
    realize (i x) = Complex.I • realize x := by
  rw [realize_eq, realize_eq x, ← Expr.realize_i, Expr.i_tmul]

lemma Expr.realize_tmul (a : Reals R) (x : Symbol d) :
    realize (a ⊗ₜ[ℚ] x) = d.act (toComplex a) (Symbol.realize x) := by
  rw [Symbol.realize_eq, ← realize_smul, smul_tmul', smul_eq_mul, mul_one]

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
