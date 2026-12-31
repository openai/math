module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSides
public import OAI.NumberTheory.Langlands.WindowLeft
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality
import OAI.NumberTheory.Langlands.CutsGap

/-! Evaluated lengths of window cylinders. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac

variable {R : Arith} {v : Place R} (e : v.Eval) (a b : ℝ) {A : R.B}

theorem redLen_cyl (B : R.B) (p : (v.redPP a b).pred A) :
    e.redLen a b ((v.redTensor a b).cyl B p) = e.redLen a b p * R.rank (R.gen B) := by
  let Y := R.obj B
  have hp := v.isLocal_red_obj p
  have hm : ((tRight Y).map (Sb.incl p)).Monic :=
    (R.bundleAction_exact B (Sb.short p)).monic
  rw [redLen_apply, redLen_apply, v.redTensor_cyl, AF.sub, ← Mor.range_seq, mul_comm]
  exact (e.len_range_aux (hp.tensor_right Y) (hm.seq (IsoA.hom_monic _))).trans
    ((e.len_iso_aux (hp.tensor_left Y) (tBraid _ _)).trans (e.len_tensor B hp))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R)

theorem Eval.redLen_lcyl {v : Place R} (e : v.Eval) (a b : ℝ)
    (A : R.B) {B : R.B} (p : (v.redPP a b).pred B) :
    e.redLen a b ((v.redTensor a b).lcyl A p) = R.rank (R.gen A) * e.redLen a b p := by
  rw [TensorPP.lcyl, RawPP.Length.map_iso_hom, redLen_cyl, mul_comm]

variable (a b : ℝ) (A B : R.Bundle)

namespace Eval

variable {v}

lemma len_lft (e : v.Eval) (X) :
    e.len (v.lft a b A B X).obj = B.rank * e.len X.obj := by
  rw [mul_comm]
  exact e.redLen_cyl a b B.inB (A := A.inB) X

lemma len_rgt (e : v.Eval) (Y) :
    e.len (v.rgt a b A B Y).obj = A.rank * e.len Y.obj := by
  rw [rgt_eq]
  exact e.redLen_lcyl a b A.inB (B := B.inB) Y

lemma gap_lft (e : v.Eval) (X Y) :
    e.gap (v.lft a b A B X) (v.lft a b A B Y) = B.rank * e.gap X Y := by
  rw [gap,gap,← lft_inf,len_lft,len_lft,mul_sub]

lemma gap_rgt (e : v.Eval) (X Y) :
    e.gap (v.rgt a b A B X) (v.rgt a b A B Y) = A.rank * e.gap X Y := by
  rw [gap,gap,← rgt_inf,len_rgt,len_rgt,mul_sub]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
