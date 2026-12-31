module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.LocalEvalLength
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSb
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatWindow

/-!
# Reading bundle reduction in the formal model
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
open scoped Ac

variable {R : Arith} (v : Place R)

/-- Any predicate in a tail window on a bundle is the range of a column. -/
public lemma red_roll (d : ℝ) (A : R.B) (p : (v.redPP (-d) 0).pred A) :
    ∃ (B : R.B) (f : Mor B A), (v.redPP (-d) 0).map f ⊤ = p := by
  -- Use the representer argument as in LatToFormal.toFormal_grow
  change R.Bundle at A
  let x := v.grow (-d) 0 A p
  let B := x.form.rep
  have hu : x.form ≤ A.form := by
    have h : x.form ≤ A.form.shift v 0 := v.grow_upper (-d) 0 A p
    simpa using h
  obtain ⟨f,hf⟩ : B.Integral A (aid _) := by
    rwa [← Bundle.integral_form, ← Form.le_iff, Form.form_rep]
  refine ⟨B, f, ?_⟩
  change ((v.reduce (-d) 0).map f).push ⊤ = p
  refine eq_of_forall_ge_iff fun Y => ?_
  rw [← integral_grow_iff v _ _ B A f, hf, ← Form.le_iff, grow_top,
    form_scalarLat, Form.shift_zero, Form.form_rep, Lat.form_le_form]
  exact grow_le_grow ..

@[expose] public section

variable [SlopeTensor R] [v.Central] (d : ℝ) {X Y : R.B}

/-- Window predicates as subobjects. Definitionally the inverse of
`formalWinSb`. -/
@[instance_reducible] def redActual (X : R.B) :
    (v.redPP (-d) 0).pred X ≃o Sb (win d (v.formalT X)) :=
  (v.forgetSb (X := win d (v.formalT X))).symm

lemma redActual_map (f : Mor X Y) (x : (v.redPP (-d) 0).pred X) :
    v.redActual d Y ((v.redPP (-d) 0).map f x) =
      ((win d).map (v.formalT.map f)).push (v.redActual d X x) := rfl

lemma redActual_pre (f : Mor X Y) (y : (v.redPP (-d) 0).pred Y) :
    v.redActual d X ((v.redPP (-d) 0).pre f y) =
      ((win d).map (v.formalT.map f)).pull (v.redActual d Y y) := rfl

lemma redActual_cyl (Y : R.B) (x : (v.redPP (-d) 0).pred X) :
    v.redActual d _ ((v.redTensor (-d) 0).cyl Y x) =
      ((win d).map (v.formalT.mul X Y).hom).push
        ((v.redActual d X x).tensor (⊤ : Sb (win d (v.formalT Y)))) := by
  obtain ⟨W,f,rfl⟩ := v.red_roll _ _ x
  rw [TensorPP.cyl_map, TensorPP.cyl_top, redActual_map, redActual_map, map_top, map_top]
  have he := ((win d).map_isIso (v.formalT.mul W Y).hom_isIso).epic
  rw [Mor.push_top, Mor.push_top, ← he.range_seq, ← AF.map_seq,
    ← v.formalT.mul_nat f (aid Y), AF.map_seq, Mor.range_seq, AF.map_aid]
  congr 1
  exact (Mor.range_tensor _ (aid (win d (v.formalT Y)))).trans (by simp)

lemma Eval.sb_redActual {v : Place R} [v.Central] (e : v.Eval)
    (x : (v.redPP (-d) 0).pred X) :
    e.length.sb (v.redActual d X x) = e.redLen (-d) 0 x := by
  let y := v.redActual d X x
  let x' : Sb (v.forget (win d (v.formalT X))) := x
  have h : (v.forget.map y.incl).range = x'.incl.range := by
    rw [Sb.range_incl]
    change v.forget.sub y = _
    rw [forget_sub]
    exact (v.redActual d X).symm_apply_apply x
  let T : v.Tors := ⟨x'.obj, v.isLocal_red_obj x⟩
  change e.length y.obj = e.length T
  apply e.length.iso
  apply v.torsSub.liftIso
  exact (Mor.Monic.iso (f := v.forget.map y.incl) y.incl_monic x'.incl_monic h)

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
