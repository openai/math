module

public import OAI.NumberTheory.Langlands.LineMul

/-! Reframed line expressions -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {ι : Type} {C D : Ac.{0}} [Tensor C] [Tensor D]
    {F : TFun C D} {R : Arith}

/-- A tag naming a form over T in the generic category D. -/
structure LineTag (ι : Type) (F : TFun C D) (T : D) where
  X : C
  expr : LineExpr ι X
  iso : IsoA (F X) T

namespace LineTag

variable {P Q : D}

def ofExpr (F : TFun C D) {X : C} (e : LineExpr ι X) : LineTag ι F (F X) :=
  ⟨X,e,.refl _⟩

def bip (p : LineTag ι F P) (q : LineTag ι F Q) : LineTag ι F (Langlands.bip P Q) :=
  ⟨_, p.expr.bip q.expr, F.bipFrame p.iso q.iso⟩

def unit : LineTag ι F (tUnit D) :=
  ⟨_, .wire _, F.unit.symm⟩

def line (i : ι) : LineTag ι F (tUnit D) :=
  ⟨_, .shift i (.wire _), F.unit.symm⟩

/-- A normalization of the product of two expressions. -/
structure Product {X Y : C} (e : LineExpr ι X) (d : LineExpr ι Y) where
  Z : C
  expr : LineExpr ι Z
  iso : IsoA Z (X ⊗ₒ Y)
  eval : ∀ {R : Arith} (G : TFun C R.B) l,
    (expr.ev G l).reframe (G.wgen.iso iso) = G.wgen.pfMul (e.ev G l) (d.ev G l)

def product {X Y : C} (e : LineExpr ι X) (d : LineExpr ι Y) : Product e d :=
  Classical.choice (by obtain ⟨_,_,_,h⟩ := e.repMul d; exact ⟨⟨_, _, _, h⟩⟩)

def mul (p : LineTag ι F P) (q : LineTag ι F Q) : LineTag ι F (P ⊗ₒ Q) :=
  let w := product p.expr q.expr
  ⟨_, w.expr, (F.iso w.iso).trans (F.mulFrame p.iso q.iso)⟩

variable (G : TFun C R.B) (l : ι → R.UnitForm) {A B : R.G}
    (p : LineTag ι G.wgen A) (q : LineTag ι G.wgen B)

def eval (p : LineTag ι G.wgen A) : Form A :=
  (p.expr.ev G l).reframe p.iso

theorem eval_ofExpr {X : C} (e : LineExpr ι X) :
    eval G l (ofExpr _ e) = e.ev G l := Form.reframe_refl _

theorem eval_unit : eval G l unit = R.unit.form := by
  unfold eval unit
  rw [Form.reframe_eq_iff_reframe_symm, IsoA.symm_symm]
  exact (Reform.of G).unit

theorem eval_bip :
    (p.bip q).eval G l = (p.eval G l).bip (q.eval G l) :=
  TFun.InFrame.bip (F := G.wgen) rfl rfl

theorem eval_mul :
    (p.mul q).eval G l = (p.eval G l).tensor (q.eval G l) := by
  simp only [mul, eval, Form.reframe_trans, Product.eval]
  exact TFun.InFrame.mul (F := G.wgen) rfl rfl

theorem eval_line (i : ι) : eval G l (line i) = l i := by
  simp only [eval, line, LineExpr.ev_shift, Form.vadd_reframe]
  change l i +ᵥ eval G l unit = _
  rw [eval_unit]
  exact add_zero (l i)

end LineTag
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
