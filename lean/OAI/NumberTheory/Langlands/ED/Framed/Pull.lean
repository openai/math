module

public import OAI.NumberTheory.Langlands.ED.Framed.FrameBasic
public import OAI.NumberTheory.Langlands.ED.RowLaws

/-! # Substitution on framed points -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Framed

open Division
open scoped Matrix

variable [Division] {k : Type} [Field k] [Algebra K0 k]
variable {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {d e e' : Type} [Fintype d] [Fintype e] [Fintype e']
variable (p : Framed k d R)

@[simp] lemma eval_castArrow {W W' V V' : Width d} (h : W = W') (h' : V = V') (f : Arrow W V) :
    p.eval (castArrow h h' f) = p.eval f := by subst_vars; rfl

variable [Laws]

lemma coprime_axis (W : Width d) (i : d) :
    IsCoprime (p.eval (s W i)) (p.eval (t W i)) := by
  classical
  simpa only [sqS_single, sqT_single, eval_castArrow] using p.coprime W (Pi.single i 1)

/-- Substitute new rows. -/
def pull (M : Matrix e d GaussRat) : Framed k e R where
  eval a := p.eval (Division.pull M a)
  eval_id _ := by rw [Division.pull_id, eval_id]
  eval_comp _ _ := by rw [Division.pull_comp, eval_comp]
  eval_add _ _ := by rw [Laws.pull_add, eval_add]
  eval_smul _ _ := by rw [Laws.pull_smul, eval_smul]
  coprime W x := by
    rw [pull_sqS, pull_sqT, eval_castArrow, eval_castArrow]
    exact p.coprime _ _

lemma eval_pull (M : Matrix e d GaussRat) {W V : Width e} (a : Arrow W V) :
    (p.pull M).eval a = p.eval (Division.pull M a) := rfl

lemma map_pull (f : R →ₐ[k] S) (M : Matrix e d GaussRat) :
    (p.pull M).map f = (p.map f).pull M := rfl

lemma eval_eq {W W' V V' : Width d} {a : Arrow W V} {b : Arrow W' V'}
    (hw : W = W') (hv : V = V') (hs : symbol a = symbol b) :
    p.eval a = p.eval b := by
  subst_vars
  rw [Laws.symbol_injective hs]

lemma pull_mul (M : Matrix e d GaussRat) (N : Matrix e' e GaussRat) :
    p.pull (N * M) = (p.pull M).pull N := by
  ext W V f
  rw [eval_pull, eval_pull, eval_pull]
  apply p.eval_eq (Width.pull_mul ..) (Width.pull_mul ..)
  rw [Laws.symbol_pull, Laws.symbol_pull, Laws.symbol_pull, Laws.changeVars_changeVars]

@[simp] lemma pull_one [DecidableEq d] : p.pull 1 = p := by
  ext W V f
  rw [eval_pull]
  apply p.eval_eq (Width.pull_one _) (Width.pull_one _)
  rw [Laws.symbol_pull, Laws.changeVars_id]

variable {z : Framed k (d ⊕ e) R} {x : Framed k d R} {y : Framed k e R}

lemma Splits.pull_fst [DecidableEq d] (h : z.Splits x y) :
    z.pull (Matrix.fromCols 1 0) = x := by
  classical
  ext W V f
  rw [eval_pull]
  trans z.eval (Division.box f (Division.id 0))
  · apply z.eval_eq (Width.pull_fst _) (Width.pull_fst _)
    rw [Laws.symbol_pull, Laws.symbol_box, Laws.symbol_id, Laws.changeVars_one, mul_one]
  · rw [h, eval_id, mul_one]

lemma Splits.pull_snd [DecidableEq e] (h : z.Splits x y) :
    z.pull (Matrix.fromCols 0 1) = y := by
  classical
  ext W V f
  rw [eval_pull]
  trans z.eval (Division.box (Division.id 0) f)
  · apply z.eval_eq (Width.pull_snd _) (Width.pull_snd _)
    rw [Laws.symbol_pull, Laws.symbol_box, Laws.symbol_id, Laws.changeVars_one, one_mul]
  · rw [h, eval_id, one_mul]

end OAI.NumberTheory.Langlands.ED.Framed
