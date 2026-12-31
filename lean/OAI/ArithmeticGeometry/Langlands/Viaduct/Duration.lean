module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TranslateCompat

/-!
# Change of window (same duration)

Supplement for the opposite-window reading of the experiment.
-/

public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

structure DurationIso (v : R.Place) (a b c d : ℝ) where
  e (X : R.B) : (v.redPP a b).pred X ≃o (v.redPP c d).pred X
  map {X Y} (f : Mor X Y) (x) : e Y ((v.redPP a b).map f x) = (v.redPP c d).map f (e X x)
  pre {X Y} (f : Mor X Y) (y) : e X ((v.redPP a b).pre f y) = (v.redPP c d).pre f (e Y y)
  cyl {X} (Y) (x) :
    e (X ⊗ₒ Y) ((v.redTensor a b).cyl Y x) = (v.redTensor c d).cyl Y (e X x)
  len (q : v.Eval) {X} (x) : q.redLen c d (e X x) = q.redLen a b x
  sp (s : Specialization v) [s.Good] (A : R.Bundle) (t : A.Cut) :
    e A.inB (s.sp a b A t) = s.sp c d A t

set_option backward.isDefEq.respectTransparency.types false in
private theorem presents (v : R.Place) {a b : ℝ} {X : R.B} (x : (v.redPP a b).pred X) :
    ∃ Z, ∃ f : Mor Z X, (v.redPP a b).map f ⊤ = x := by
  obtain ⟨U, h⟩ := v.reduce_surjective a b (Bundle.obj X) x
  exact ⟨Bundle.of U.obj, U.incl, (Mor.push_top _).trans h⟩

theorem durationIso (v : R.Place) {a b c d : ℝ} (h : width a b = width c d) :
    Nonempty (DurationIso v a b c d) := by
  let e (X) : (v.redPP a b).pred X ≃o (v.redPP c d).pred X := v.translate h (R.obj X)
  have hm {X Y} (f : Mor X Y) x :
      e Y ((v.redPP a b).map f x) = (v.redPP c d).map f (e X x) :=
    v.translate_push h (R.obj.map f) x
  refine ⟨{
    e := e
    map := hm
    pre := fun f => v.translate_pull h (R.obj.map f)
    cyl := ?_
    len := fun q X x => q.len_translate (X := R.obj X) h x
    sp := fun s _ => s.translate_sp h
  }⟩
  intro X Y x
  obtain ⟨_, f, rfl⟩ := presents v x
  simp only [TensorPP.cyl_map, hm, map_top, TensorPP.cyl_top]

end OAI.ArithmeticGeometry.Langlands.Viaduct
