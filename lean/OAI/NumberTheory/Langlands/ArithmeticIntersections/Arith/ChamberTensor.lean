module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireSys
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RedSp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ChamberObs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.WindowEvalSize
public import OAI.NumberTheory.Langlands.ObsPull
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality
import OAI.NumberTheory.Langlands.TensorPP.PPDesc
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.PP.TrackBasic

/-!
# API for specialization of cylinder tensors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

/-- Interface for the theorem that window specialization preserves cylinders. -/
class RedSpTensor : Prop where
  ppSp_cyl' {R : Arith} {v : Place R} (s : Specialization v) [s.Good]
      (a b : ℝ) (B : R.B) {A : R.B} (p : R.gen.pp.pred A) :
    s.ppSp a b (R.genTensor.cyl B p) =
      (v.redTensor a b).cyl B (s.ppSp a b p)

variable {R : Arith}

variable {C : Ac} [Tensor C] (F : TFun C R.B)

theorem wireOver_cyl_seq (Y : C) {X : C} (p : (R.wireOver F).pred X) :
    (R.wireOver F).ten.cyl Y p =
      R.gen.pp.map (F.mul X Y).hom (R.genTensor.cyl (F Y) p) :=
  Mor.seq_push (aid _) (R.gen.map (F.mul X Y).hom) ((tRight (R.gen (F Y))).sub p)

namespace Specialization

variable [RedSpTensor] {v : Place R} (s : Specialization v) [s.Good]

theorem ppSp_cyl (a b : ℝ) (B : R.B) {A : R.B} (p : R.gen.pp.pred A) :
    s.ppSp a b (R.genTensor.cyl B p) =
      (v.redTensor a b).cyl B (s.ppSp a b p) :=
  RedSpTensor.ppSp_cyl' ..

theorem ppSp_wire_cyl (a b : ℝ) (Y : C) {X : C} (p : (R.wireOver F).pred X) :
    s.ppSp a b ((R.wireOver F).ten.cyl Y p) =
      ((v.redTensor a b).pull F).cyl Y (s.ppSp a b p) := by
  rw [wireOver_cyl_seq]
  refine ((s.spMap a b).sp_map_iso ..).trans ?_
  exact congrArg ((v.redPP a b).map _) (s.ppSp_cyl a b (F Y) p)

end Specialization

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

end

end

/-!
# Tensor cylinders on a chamber
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac

variable {R : Arith} {v : Place R} (e : v.Eval) (a b : ℝ) {A : R.B}

theorem redLen_dist_cyl (B : R.B) (p q : (v.redPP a b).pred A) :
    (e.redLen a b).dist ((v.redTensor a b).cyl B p) ((v.redTensor a b).cyl B q) =
      (e.redLen a b).dist p q * R.rank (R.gen B) := by
  rw [RawPP.Length.dist, ← TensorPP.cyl_sup, ← TensorPP.cyl_inf, redLen_cyl, redLen_cyl,
    RawPP.Length.dist, sub_mul]

variable [RankQuotients.{0}]

theorem exists_chamberTensor :
    ∃ T, (v.redTensor a b).Compat T (e.Q a b).toHom :=
  (v.redTensor a b).exists_desc (e.Q a b).toHom (fun {_} => (e.Q a b).surj) (by
    intro B A p q h
    apply (e.Q a b).eq_iff.mpr
    rw [e.redLen_dist_cyl, (e.Q a b).eq_iff.mp h, zero_mul])

/-- Tensor cylinders on the chamber. -/
def chamberTensor : TensorPP (e.chamber a b).toRawPP :=
  (e.exists_chamberTensor a b).choose

theorem chamberTensor_compat :
    (v.redTensor a b).Compat (e.chamberTensor a b) (e.Q a b).toHom :=
  (e.exists_chamberTensor a b).choose_spec

theorem Q_cyl (B : R.B) (p : (v.redPP a b).pred A) :
    e.Q a b ((v.redTensor a b).cyl B p) = (e.chamberTensor a b).cyl B (e.Q a b p) :=
  e.chamberTensor_compat a b B p

theorem chamber_len_cyl (B : R.B) (p : (e.chamber a b).pred A) :
    (e.chamber a b).len ((e.chamberTensor a b).cyl B p) =
      (e.chamber a b).len p * R.rank (R.gen B) := by
  obtain ⟨p,rfl⟩ := (e.Q a b).surj p
  rw [← Q_cyl, RankQuot.len_app, RankQuot.len_app, redLen_cyl]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

end

end

/-!
# Window markers and cylinders
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R)

private theorem red_cyl_range (a b c d : ℝ) (A B : R.B) :
    (v.redTensor c d).cyl B ((v.slideAT a b c d).app A).range =
      ((v.slideAT a b c d).app (A ⊗ₒ B)).range := by
  rw [← Mor.push_top, red_cyl_slide, TensorPP.cyl_top, Mor.push_top]

theorem cyl_redMark (a b t : ℝ) (A B : R.B) :
    (v.redTensor a b).cyl B (v.redMark a b t A) =
      v.redMark a b t (A ⊗ₒ B) :=
  v.red_cyl_range ..

theorem Eval.cyl_mark [RankQuotients.{0}] {v : Place R} (e : v.Eval)
    (a b t : ℝ) (A B : R.B) :
    (e.chamberTensor a b).cyl B (e.mark a b t A) =
      e.mark a b t (A ⊗ₒ B) := by
  rw [← Q_redMark, ← Q_cyl, cyl_redMark, Q_redMark]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

end

/-!
# Reading a chamber on wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac

variable [RankQuotients.{0}] {R : Arith} {v : Place R}
variable (e : v.Eval) (s : Specialization v) [s.Good] (a b : ℝ)

theorem atSp_cyl [RedSpTensor] (B : R.B) {A : R.B} (p : R.gen.pp.pred A) :
    e.atSp s a b (R.genTensor.cyl B p) =
      (e.chamberTensor a b).cyl B (e.atSp s a b p) := by
  unfold atSp
  rw [Specialization.ppSp_cyl, Q_cyl]

variable {C : Ac} [Tensor C] (F : TFun C R.B)

/-- Chamber observation on wires. -/
def obsOver [EvalRank] :
    Obs (R.wireOver F).toRankPP ((e.chamber a b).pull F.toAF) :=
  (e.obs s a b).pull F.toAF

theorem obsOver_scale [EvalRank] : (e.obsOver s a b F).scale = width a b := rfl

theorem obsOver_sp [EvalRank] {X : C} (p : (R.wireOver F).pred X) :
    (e.obsOver s a b F).sp p = e.atSp s a b p := rfl

theorem atSp_wire_cyl [RedSpTensor] (Y : C) {X : C} (p : (R.wireOver F).pred X) :
    e.atSp s a b ((R.wireOver F).ten.cyl Y p) =
      ((e.chamberTensor a b).pull F).cyl Y (e.atSp s a b p) := by
  unfold atSp
  rw [Specialization.ppSp_wire_cyl, TensorPP.pull_cyl, RawPP.Hom.app_map, Q_cyl]
  rfl

theorem wire_cyl_mark (t : ℝ) (X Y : C) :
    ((e.chamberTensor a b).pull F).cyl Y (e.mark a b t (F X)) =
      e.mark a b t (F (X ⊗ₒ Y)) := by
  rw [TensorPP.pull_cyl, cyl_mark, PP.Mark.iso]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

end

end
