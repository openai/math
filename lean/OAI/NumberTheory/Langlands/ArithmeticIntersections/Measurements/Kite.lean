module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Fork
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Recovered
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PureWire.Duration

/-!
# Binary test

A kite consists of a center and two wings (pure wires), and a gate
on each wing controlled by the center. We test a four-generator
cone of flags for additivity; if it passes, we have exact
additivity of motion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped NNReal

variable {I : Type} {c : Clock I}

/-- Controlled gates on two wings. -/
structure Kite (c : Clock I) where
  C : PureWire c
  X : PureWire c
  Y : PureWire c
  g : Control C X
  h : Control C Y
  cm : C.mass = 1
  xm : X.mass = 1
  ym : Y.mass = 1

namespace Kite

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

section Polarization

variable {A : Type*} [AddCommSemigroup A] (F : A → Score2 L)

private def defect (a b c : A) : ℝ :=
  (F (a+b)).pair (F c) - (F a).pair (F c) - (F b).pair (F c)

variable (h : ∀ a b, F (a+b) = F a + F b)
include h

private theorem cyclic (a b c : A) : defect F a b c = defect F b c a := by
  have n (x y : A) : (F (x+y)).pair (F (x+y)) =
      (F x).pair (F x) + (F y).pair (F y) + 2 * (F x).pair (F y) := by
    rw [h]
    exact Score.add_pair_self (Score2.l2 _) (Score2.l2 _)
  have i := n (a+b) c
  rw [n a b, add_assoc, add_comm a (b+c), n (b+c) a, n b c] at i
  unfold defect
  rw [Score.pair_comm (F a).toScore (F c).toScore, Score.pair_comm (F b).toScore (F a).toScore]
  linarith

private theorem twice (a : A) : F (a+a) = (F a).scale 2 := by
  rw [h]
  apply Score2.toScore_injective
  rw [Score2.toScore_add, Score2.toScore_scale, show (2:ℝ) = 1+1 by norm_num,
    Score.scale_add _ zero_le_one zero_le_one, Score.scale_one]

private theorem mul (a b c : A) : defect F a b (c+c) = 2 * defect F a b c := by
  simp only [defect, twice F h, Score2.toScore_scale, Score.pair_scale _ _ zero_le_two]
  ring

theorem polarize (a b c : A) :
    (F (a+b)).pair (F c) = (F a).pair (F c) + (F b).pair (F c) := by
  have d : defect F (a+a) (b+b) c = 2 * defect F a b c := by
    rw [defect, add_add_add_comm]
    simp only [twice F h, Score2.toScore_scale, Score.scale_pair _ _ zero_le_two, defect]
    ring
  rw [cyclic F h, mul F h, cyclic F h (b+b), mul F h, cyclic F h c] at d
  unfold defect at d
  linarith

end Polarization

abbrev Weights := ℝ≥0 × ℝ≥0

def ray (x y : Score2 L) (a : Weights) : Score2 L :=
  x.scale a.1 + y.scale a.2

section
variable (x y : Score2 L)

theorem ray_add (a b : Weights) :
    ray x y (a+b) = ray x y a + ray x y b := by
  have X := x.realizes_fst y
  have Y := x.realizes_snd y
  apply Score2.toScore_injective
  exact ((X.scale (a+b).1.coe_nonneg).add (Y.scale (a+b).2.coe_nonneg)).eq_of
    (((X.scale a.1.coe_nonneg).add (Y.scale a.2.coe_nonneg)).add
     ((X.scale b.1.coe_nonneg).add (Y.scale b.2.coe_nonneg)))
    (fun _ => by simp; ring)

theorem ray_zero : ray x y 0 = 0 := by
  apply Score2.toScore_injective
  simp [ray]

theorem ray_first : ray x y (1,0) = x := by
  apply Score2.toScore_injective
  simp [ray]

theorem ray_second : ray x y (0,1) = y := by
  apply Score2.toScore_injective
  simp [ray]

theorem ray_zero_zero (a : Weights) : ray (0 : Score2 L) 0 a = 0 := by
  apply Score2.toScore_injective
  simp [ray]

theorem ray_mean (hx : x.mean = 0) (hy : y.mean = 0) (a : Weights) :
    (ray x y a).mean = 0 := by
  rw [ray, Score2.toScore_add, Score.mean_add (Score2.l2 _).l1 (Score2.l2 _).l1,
    Score2.toScore_scale, Score2.toScore_scale,
    Score.mean_scale _ a.1.coe_nonneg, Score.mean_scale _ a.2.coe_nonneg,
    hx, hy, mul_zero, mul_zero, add_zero]

private theorem zadd : 0 + x = x := Score2.toScore_injective (zero_add _)

private theorem addz : x + 0 = x := Score2.toScore_injective (add_zero _)

/-- Our test on four flags. -/
def Cone (x z y w : Score2 L) : Prop :=
  ∀ a b a' b',
    (ray x z a + ray y w b) + (ray x z a' + ray y w b') =
      ray x z (a+a') + ray y w (b+b')

private theorem cone_pair (z w : Score2 L) (p : Cone x z y w) :
    (x+y).pair (z+w).toScore = x.pair z + y.pair w + (x.pair w + y.pair z) := by
  let F (a : Weights × Weights) := ray x z a.1 + ray y w a.2
  have pol := polarize F (fun a b => (p a.1 a.2 b.1 b.2).symm)
  have i (a b c d) :
      (F (a+b)).pair (F (c+d)) = (F a).pair (F c) + (F b).pair (F d) +
        ((F a).pair (F d) + (F b).pair (F c)) := by
    have pol' r : (F r).pair (F (c+d)) = (F r).pair (F c) + (F r).pair (F d) := by
      rw [Score.pair_comm, pol, Score.pair_comm (F c).toScore, Score.pair_comm (F d).toScore]
    rw [pol, pol', pol']
    ring
  simpa only [F, Prod.fst_add, Prod.snd_add, add_zero, zero_add,
    ray_zero, ray_first, ray_second, zadd, addz] using
    i ((1,0),0) (0,(1,0)) ((0,1),0) (0,(0,1))

private theorem cone_dist (z w : Score2 L) (p : Cone x z y w)
    (xz : x.pair y = z.pair w) (xs : x.pair w = x.pair y) (ys : y.pair z = x.pair y) :
    dist (x+y) (z+w) ^ 2 = dist x z ^ 2 + dist y w ^ 2 := by
  rw [Score2.dist_sq_pair, cone_pair x y z w p,
    Score2.dist_sq_pair, Score2.dist_sq_pair,
    Score2.toScore_add, Score2.toScore_add,
    Score.add_pair_self x.l2 y.l2, Score.add_pair_self z.l2 w.l2,
    xs, ys, xz]
  ring
end

variable (p : Kite c)

abbrev wire := p.C.tensor (p.X.tensor p.Y)

def gate := (p.g.both p.h).relabel

theorem mass : p.wire.mass = 1 := by simp [wire, p.cm, p.xm, p.ym]

variable {K : Ac} [Tensor K] [Abel K] [Measured K] [LengthComplete K] [TensorMeasured K]
  {F : Frame c K} (v : F.Valid)
  (x : F.Flag p.X) (y : F.Flag p.Y)

def port : F.Flag p.wire := F.pack _ _ 0 (F.pack _ _ x 0)
def starboard : F.Flag p.wire := F.pack _ _ 0 (F.pack _ _ 0 y)

def left := ray (p.port x) (p.gate.act v (p.port x))
def right := ray (p.starboard y) (p.gate.act v (p.starboard y))

def Test := Cone (p.port x) (p.gate.act v (p.port x))
  (p.starboard y) (p.gate.act v (p.starboard y))

theorem left_add (a b) : p.left v x (a+b) = p.left v x a + p.left v x b :=
  ray_add ..

theorem right_add (a b) : p.right v y (a+b) = p.right v y a + p.right v y b :=
  ray_add ..

theorem left_mean (hx : x.mean = 0) (a) : (p.left v x a).mean = 0 := by
  apply ray_mean <;> simp [port, v.mean_pack, hx]

theorem right_mean (hy : y.mean = 0) (a) : (p.right v y a).mean = 0 := by
  apply ray_mean <;> simp [starboard, v.mean_pack, hy]

theorem left_zero (a) : p.left v 0 a = 0 := by
  simp [left, port, Frame.pack_zero_zero, ray_zero_zero]

theorem right_zero (a) : p.right v 0 a = 0 := by
  simp [right, starboard, Frame.pack_zero_zero, ray_zero_zero]

open Relabel

private theorem distL : dist (p.port x) (p.gate.act v (p.port x)) ^ 2 =
    motion v.toLaw p.g x := by
  rw [port, gate, Control.both_left, ← v.wingL_pack,
    Score2.dist_sq_pair, v.pair_wingL, v.pair_wingL, v.pair_wingL, p.ym,
    one_mul, one_mul, one_mul, ← Score2.dist_sq_pair, Frame.zero_pack]
  rfl

private theorem distR : dist (p.starboard y) (p.gate.act v (p.starboard y)) ^ 2 =
    motion v.toLaw p.h y := by
  rw [starboard, gate, Control.both_right, ← v.wingR_pack,
    Score2.dist_sq_pair, v.pair_wingR, v.pair_wingR, v.pair_wingR, p.xm,
    one_mul, one_mul, one_mul, ← Score2.dist_sq_pair, Frame.zero_pack]
  rfl

theorem movement (pos : p.Test v x y) :
    motion v.toLaw (p.g.both p.h) (F.pack _ _ x y) =
      motion v.toLaw p.g x + motion v.toLaw p.h y := by
  have r : F.right p.C _ (F.pack _ _ x y) = p.port x + p.starboard y := by
    rw [port, starboard, ← Frame.pack_add, ← Frame.pack_add, zadd, addz, zadd,
      Frame.zero_pack]
  rw [← p.distL v, ← p.distR v]
  change dist _ (p.gate.act v _) ^ 2 = _
  rw [r, act_add]
  refine cone_dist _ _ _ _ pos (pair_act ..).symm ?_ ?_
  · rw [starboard, port, gate, Control.both_two, trans_act, Control.first_pack_zero]
    conv_lhs => lhs; rw [← Control.second_pack_zero v p.h]
    exact pair_act ..
  · rw [starboard, port, gate, Control.both_one, trans_act, Control.second_pack_zero]
    conv_lhs => lhs; rw [← Control.first_pack_zero v p.g]
    rw [pair_act, Score.pair_comm]

end Kite
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
