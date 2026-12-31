module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Stencil

/-!
# Encoding a gauged ink row by one expression
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory Sites Global Via TensorProduct

variable {k : Type} [Field k] [Points k] {R S : CommAlgCat.{0} k}
variable {d : Deco R} {d' : Deco S} {f : R ⟶ S}
variable {ι : Type} {n : ℕ}

namespace Expr

def part (a : Complexes R) : Reals R := ⟨fun x => (a x).re, Complex.continuous_re.comp a.continuous⟩

def partI (a : Complexes R) : Reals R := ⟨fun x => (a x).im, Complex.continuous_im.comp a.continuous⟩

/-- Encode complex coefficient multiplication. -/
def times (a : Complexes R) (x : Expr d) : Expr d :=
  part a • x + i (partI a • x)

lemma times_map (h : d.Hom d' f) (a : Complexes R) (x : Expr d) :
    times (glaze f a) (Expr.map h x) = Expr.map h (times a x) := by
  rw [times,times,map_add,map_i,map_reals_smul,map_reals_smul]
  rfl

lemma realize_times [HaveOmega k] (a : Complexes R) (x : Expr d) :
    realize (times a x) = d.act a (realize x) := by
  rw [times,map_add,realize_i,realize_smul,realize_smul]
  have e : toComplex (part a) + Complex.I • toComplex (partI a) = a :=
    ContinuousMap.ext fun z => by
      change ↑(a z).re + Complex.I * ↑(a z).im = _
      rw [mul_comm,Complex.re_add_im]
  rw [← LinearMap.smul_apply,← map_smul,← LinearMap.add_apply,← map_add,e]

end Expr

namespace Ink

def term (p : Ink d ι n) (i : ι) : Expr d :=
  1 ⊗ₜ[ℚ] p.sym i none + ∑ j, Expr.times (p.ink i j) (1 ⊗ₜ[ℚ] p.sym i (some j))

lemma term_map (h : d.Hom d' f) (p : Ink d ι n) (i : ι) :
    (p.map h).term i = Expr.map h (p.term i) := by
  simp only [term,map_add,map_sum,← Expr.times_map,Expr.map_tmul,map_one,map]

lemma realize_term [HaveOmega k] (p : Ink d ι n) (i : ι) :
    Expr.realize (p.term i) = p.val i := by
  simp only [term,map_add,map_sum,Expr.realize_times]
  rfl

variable [Fintype ι] [DecidableEq ι]

def code (p : Ink d ι n) (u : Cuff ι R) (i : ι) : Expr d :=
  ∑ j, Expr.times (u.val i j).val (p.term j)

lemma code_map (h : d.Hom d' f) (p : Ink d ι n) (u : Cuff ι R) (i : ι) :
    (p.map h).code (cuff f u) i = Expr.map h (p.code u i) := by
  simp only [code,map_sum,term_map,← Expr.times_map]
  rfl

lemma realize_code [HaveOmega k] (p : Ink d ι n) (u : Cuff ι R) (i : ι) :
    Expr.realize (p.code u i) = paint u p.val i := by
  simp only [code,map_sum,Expr.realize_times,realize_term]
  rfl

end Ink
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
