module
public import OAI.NumberTheory.EllipticRank.Particle.Flow

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Game

variable (g : Game)

def bill (y : g.Tape) (w : g.Cost) :=
  ∑ t ∈ range g.R, ∑ i, (y t i).eval (fun c => g.q t i c * w i c)

theorem bill_mono (y) {w z : g.Cost} (h : ∀ i c, w i c ≤ z i c) :
    g.bill y w ≤ g.bill y z :=
  sum_le_sum fun t _ => sum_le_sum fun i _ => (y t i).mono fun c =>
    mul_le_mul_of_nonneg_left (h i c) (g.Q_nonneg ..)

theorem bill_flat {y : g.Tape}
    (h : ∀ t, t < g.R → ∀ i, (y t i).eval (g.q t i) = (g.x t i).eval (g.q t i)) (z : ℝ) :
    g.bill y (fun _ _ => z) = g.R*z := by
  rw [show (g.R:ℝ)*z = ∑ _t ∈ range g.R, z by simp]
  refine sum_congr rfl fun t ht => ?_
  simp only [eval_mul_right, h t (mem_range.mp ht), q, g.eval_Q, ← sum_mul]
  rw [← FMeasure.eval_sum _ univ (fun a i => g.hit i a)]
  simp [hit,g.one]

private def wealth (D : ℕ → g.Plan) (w : g.Cost) t :=
  ∑ i, (g.float D t i).eval (w i)

private theorem telescope {y : g.Tape} {D : ℕ → g.Plan}
    (h : ∀ t, t < g.R → ∀ i, (y t i).toFMeasure = g.float D t i) (w : g.Cost) :
    g.bill y w =
      ∑ t ∈ range g.R, (D t).eval (g.rival w) -
        (g.wealth D w g.R - g.wealth D w 0) := by
  rw [← sum_range_sub (g.wealth D w), ← sum_sub_distrib]
  refine sum_congr rfl fun t ht => ?_
  unfold rival wealth
  rw [FMeasure.eval_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [h t (mem_range.mp ht),float,eval_rise]
  simp only [sub_mul, one_mul, FMeasure.eval_sub, q, arrivals, FMeasure.eval_bind]
  ring

theorem bill_float {y : g.Tape} {D : ℕ → g.Plan}
    (h : ∀ t, t < g.R → ∀ i, (y t i).toFMeasure = g.float D t i) {w : g.Cost}
    (hw : g.Box w) :
    g.bill y w ≤ ∑ t ∈ range g.R, (D t).eval (g.rival w) + g.n*g.M := by
  have endpt : 0 ≤ g.wealth D w g.R :=
    sum_nonneg fun i _ => (g.float D _ i).nonneg fun c => zero_le_one.trans (hw i c).1
  have start : g.wealth D w 0 ≤ g.n*g.M := by
    rw [show (g.n:ℝ)*g.M = ∑ _i : g.I, g.M by simp [n]]
    refine sum_le_sum fun i _ => ?_
    rw [float]; exact eval_le _ fun c => (hw i c).2
  rw [g.telescope h]
  linarith
