module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FoamGLift
public import OAI.ArithmeticGeometry.Langlands.FoamSpray.Split
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
public import OAI.NumberTheory.Langlands.OfCategoryIndependent
public import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.ThermometerLift
import OAI.NumberTheory.Langlands.Score2.Gaussian

/-!
# Generic flag gives Foam
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith EN Selection

variable {K : LabelKit} {R : Arith} [HaveSys] [Coherent R] [NeutralTensor R]
  {N : Sky K R} (G : GLift N) [G.Sound] (t : Time) {A : Lab K}

namespace GLift

open ArithmeticGeometry.Langlands

section
omit [HaveSys] [Coherent R]

private theorem pair_wires (X Y : R.N) :
    R.wires.pair X Y = Sb.pair (R.nGen X) (R.nGen Y) := by
  ext
  · exact R.wires_cyl _ _
  · exact R.wires_lcyl _ _

private theorem mass_wires : R.wires.mass = len R.N := by
  funext X
  exact Sb.rk_top _

private theorem inWire_wires {X : R.N} (m : Meter (Sb X) ℝ) :
    m.inWire R.wires mass_wires = m.push (R.scales_nGen.rankHom X) := by
  refine Meter.ext fun a _ => ?_
  rw [Meter.cell_inWire, Meter.cell_push]
  change (R.nGen.map (m.proj a)).push ⊤ = R.nGen.sub (m.cell a)
  rw [Mor.push_top, ← R.exact_nGen.sub_range, Meter.proj_range]

end

theorem pos_wires (h : R.wires.mass = len R.N) :
    (G.spray t).pos R.wires h A = G.flag t (anchor N.gen A 1) := by
  apply Score2.toScore_injective
  rw [FoamSpray.pos_toScore, FoamSpray.meter, inWire_wires, Meter.score_push]
  exact G.thermometer_pos t A

theorem neg_wires (h : R.wires.mass = len R.N) :
    (G.spray t).neg R.wires h A = G.flag t (anchor N.gen A (-1)) := by
  apply Score2.toScore_injective
  rw [FoamSpray.neg_toScore, FoamSpray.meter, inWire_wires, Meter.negScore_push]
  exact G.thermometer_neg t A

theorem square_flag (x : State N.gen A) :
    (G.spray t).Square R.wires (A := A) (fun n => G.flag (t.dyadic n) x) := by
  intro n
  rw [pair_wires]
  apply Score2.toScore_injective
  have h := congrArg (fun x => ((G.row (t.dyadic n) A).toScore x).toScore)
    (G.squareGen (t.dyadic n) x)
  beta_reduce at h
  rw [Row.toScore_act, Row.toScore_mul] at h
  exact h

theorem foam_flag (x : State N.gen A) :
    (G.spray t).Foam R.wires (A := A) (G.flag t x) where
  roots := ⟨_, rfl, G.square_flag t x⟩
  gauss := by
    change (G.flag t x).law =
      ProbabilityTheory.gaussianReal 0 (dist (G.flag t x) 0 ^ 2).toNNReal
    rw [G.law_flag, ← G.flag_zero t A, G.dist_flag_sq]
  split := by
    erw [FoamSpray.split_iff_pairing _ _ mass_wires, pos_wires, neg_wires]
    change pairing (G.flag t (anchor N.gen A 1)) (G.flag t x) +
      pairing (G.flag t (anchor N.gen A (-1))) (G.flag t x) = 0
    rw [G.pairing_flag, G.pairing_flag,
      pairing_comm _ x, pairing_anchor, pairing_comm _ x, pairing_anchor]
    ring



section

variable (S : WireSys R.N) [S.Complete] [S.Independent] (hS : S.mass = len R.N)

private def lowerMeter (n : ℕ) (A : Lab K) :
    Meter (Sb (C := R.N) ((G.spray t).rep n A)) ℝ :=
  let m := (G.thermometer (t.dyadic (n+1))).m A
  (m.tensorAdd m).via (((G.spray t).square n).app A)

private theorem square_pos_iff :
    (G.spray t).Square S (A := A) (fun n => (G.spray (t.dyadic n)).pos S hS A) ↔
      ∀ n, ((G.lowerMeter t n A).inWire S hS).score =
        (((G.thermometer (t.dyadic n)).m A).inWire S hS).score := by
  refine forall_congr' fun n => ?_
  erw [← Score2.toScore_injective.eq_iff, RankHom.toScore_mapScore2,
    IndepPair.toScore_tensor2, FoamSpray.pos_toScore, FoamSpray.pos_toScore]
  unfold lowerMeter
  dsimp only
  rw [Meter.inWire_via, Meter.score_push,
    ((G.thermometer _).joint A A).inWire_tensorAdd S hS, Meter.score_tensor_add]
  rfl

private theorem square_neg_iff :
    (G.spray t).Square S (A := A) (fun n => (G.spray (t.dyadic n)).neg S hS A) ↔
      ∀ n, ((G.lowerMeter t n A).inWire S hS).negScore =
        (((G.thermometer (t.dyadic n)).m A).inWire S hS).negScore := by
  refine forall_congr' fun n => ?_
  erw [← Score2.toScore_injective.eq_iff, RankHom.toScore_mapScore2,
    IndepPair.toScore_tensor2, FoamSpray.neg_toScore, FoamSpray.neg_toScore]
  unfold lowerMeter
  dsimp only
  rw [Meter.inWire_via, Meter.negScore_push,
    ((G.thermometer _).joint A A).inWire_tensorAdd S hS, Meter.negScore_tensor_add]
  rfl

private theorem lowerMeter_eq (n) :
    G.lowerMeter t n A = (G.thermometer (t.dyadic n)).m A := by
  suffices h : (G.lowerMeter t n A).inWire R.wires mass_wires =
      ((G.thermometer (t.dyadic n)).m A).inWire R.wires mass_wires by
    rw [inWire_wires, inWire_wires] at h
    exact Meter.push_injective (by simp) h
  apply Meter.ext_score
  · exact (G.square_pos_iff t R.wires mass_wires).mp (by
      simp_rw [pos_wires]
      exact G.square_flag t (anchor N.gen A 1)) n
  · exact (G.square_neg_iff t R.wires mass_wires).mp (by
      simp_rw [neg_wires]
      exact G.square_flag t (anchor N.gen A (-1))) n

theorem square_pos :
    (G.spray t).Square S (A := A) (fun n => (G.spray (t.dyadic n)).pos S hS A) :=
  (G.square_pos_iff t S hS).mpr fun n => by rw [G.lowerMeter_eq]

omit [S.Independent] in
theorem law_pos :
    ((G.spray t).pos S hS A).law =
      ProbabilityTheory.gaussianReal 0 (t.val * N.gen.rate A).toNNReal := by
  rw [FoamSpray.pos_toScore, FoamSpray.meter, Meter.law_score, Meter.measure_inWire]
  simp [spray, thermometer_measure]

theorem square_neg :
    (G.spray t).Square S (A := A) (fun n => (G.spray (t.dyadic n)).neg S hS A) :=
  (G.square_neg_iff t S hS).mpr fun n => by rw [G.lowerMeter_eq]

omit [S.Independent] in
theorem law_neg :
    ((G.spray t).neg S hS A).law =
      ProbabilityTheory.gaussianReal 0 (t.val * N.gen.rate A).toNNReal := by
  rw [FoamSpray.neg_toScore, FoamSpray.meter, Meter.law_negScore, Meter.measure_inWire]
  simp [spray, thermometer_measure, ProbabilityTheory.gaussianReal_map_neg]

theorem spray_hot : (G.spray t).Hot S hS where
  foam_pos A := ⟨⟨_, rfl, G.square_pos t S hS⟩, Score2.law_eq_gaussian
    (by rw [law_pos]; infer_instance) (by rw [Score.mean, law_pos]; simp),
    (G.spray t).split_pos S hS⟩
  foam_neg A := ⟨⟨_, rfl, G.square_neg t S hS⟩, Score2.law_eq_gaussian
    (by rw [law_neg]; infer_instance) (by rw [Score.mean, law_neg]; simp),
    (G.spray t).split_neg S hS⟩

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
