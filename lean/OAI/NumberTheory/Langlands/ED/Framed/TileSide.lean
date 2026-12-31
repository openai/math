module

public import OAI.NumberTheory.Langlands.ED.Tile
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.ED.Framed.Pull
import OAI.NumberTheory.Langlands.ED.RowLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta

/-!
# Side faces of split tiles
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Framed
open Division Laws FundamentalCurve ArithmeticIntersections

variable {d e : Type}

public lemma twice_rightRow (x : e → GaussRat) :
    twice (rightRow (d := d) x) = (0 : Width d).sum (twice x) := by
  ext (i|i) (j|j) : 2 <;> simp [twice, Matrix.vecMulVec_apply, Width.sq_val, rightRow]

public lemma twice_leftRow (x : d → GaussRat) :
    twice (leftRow (e := e) x) = (twice x).sum (0 : Width e) := by
  ext (i|i) (j|j) : 2 <;> simp [twice, Matrix.vecMulVec_apply, Width.sq_val, leftRow]

variable [Fintype d] [Fintype e] [Division] [Laws]
variable {k B : Type} [Field k] [Algebra K0 k] [CommRing B] [Algebra k B]
variable {p : Framed k d B} {q : Framed k e B} {j : Framed k (d ⊕ e) B}

public lemma Splits.system_right (h : j.Splits p q) (W : Width d) (V : Width e) (x) :
    j.system (W.sum V) (rightRow x) = q.system V x := by
  classical
  have add : W.sum (V + twice x) = W.sum V + twice (rightRow x) := by
    rw [twice_rightRow, ← Width.sum_add]; simp
  have roweq : row (rightRow (d := d) x) = row x * Matrix.fromCols 0 1 := by
    rw [Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_one]
    ext i (j|j) <;> rfl
  have aux (a : Arrow V (V + twice x)) :
      j.eval (castArrow rfl add (Division.box (Division.id W) a)) = q.eval a := by
    rw [eval_castArrow,h,p.eval_id,one_mul]
  have as' : sqS (W.sum V) (rightRow x) = castArrow rfl add (Division.box (Division.id W) (sqS V x)) :=
    symbol_injective (by
      rw [symbol_castArrow,symbol_box,symbol_id,changeVars_one,one_mul,
        symbol_sqS,symbol_sqS,changeVars_changeVars,roweq])
  have at' : sqT (W.sum V) (rightRow x) = castArrow rfl add (Division.box (Division.id W) (sqT V x)) :=
    symbol_injective (by
      rw [symbol_castArrow,symbol_box,symbol_id,changeVars_one,one_mul,
        symbol_sqT,symbol_sqT,changeVars_changeVars,roweq])
  apply Trop.System.ext
  rw [sub_system,sub_system,as',at',aux,aux]

variable {R : Arith} {s : k →+* R.k} {X : R.Bundle}
variable {ρ : B →ₐ[k] R.End s X.gen}

public lemma Tile.right {L} (hj : j.Tile X ρ L) (h : j.Splits p q)
    (W : Width d) : q.Tile X ρ (fun V => L (W.sum V)) where
  rat := hj.rat
  step V x := by
    have g := hj.step (W.sum V) (rightRow x)
    rw [h.system_right, twice_rightRow, ← Width.sum_add, add_zero] at g
    exact g

omit [Laws] in
public lemma Tile.comap [(X.meter s).Regular] [(X.meter s).Carries (X.meter s).height]
    {C : Type} [CommRing C] [Algebra k C] (f : C →ₐ[k] B)
    {q : Framed k d C} {L} (h : (q.map f).Tile X ρ L) : q.Tile X (ρ.comp f) L where
  rat b := h.rat _
  step W x := by
    have hr : (Reading.fixed ρ).OK (X.meter s) :=
      { rat := fun _ => h.rat
        pos := fun _ => zero_lt_one
        bound := fun b => ⟨_, fun _ => (mul_one ((X.meter s).height (ρ b))).symm.le⟩ }
    have hp := h.step W x
    rw [system_map] at hp
    refine ⟨hp.left,hp.right,fun b hb => hp.int (f b) ?_,?_⟩
    · rw [Trop.System.sub_map]
      exact ⟨b,hb,rfl⟩
    · rw [← hp.rate,Trop.System.term_map]
      exact hr.beta_comp _ f _

end OAI.NumberTheory.Langlands.ED.Framed
