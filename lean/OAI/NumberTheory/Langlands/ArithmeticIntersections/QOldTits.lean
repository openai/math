module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QAPI
public import OAI.NumberTheory.Langlands.LMS.TitsAPI
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.LMS.PullMore
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarTitsAPI
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder

/-!
# Lift old local embedding to the Tits system
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.Filter _root_.Topology

private theorem lift_dir {C : Ac} [Tensor C] [Rows C]
    {G S T : LMS C} [G.Cone] [T.Cone] (a : G.Solar S) (b : T.Solar S)
    (ha : ∀ {A} (x y : G A), Tendsto
      (fun t => dist (a (dilate t x)) (a (dilate t y)) / t) atTop (𝓝 (dist x y)))
    (hb : ∀ {A} (x y : T A), Tendsto
      (fun t => dist (b (dilate t x)) (b (dilate t y)) / t) atTop (𝓝 (dist x y)))
    (lift : ∀ {A} (x : G A), ∃ y : T A, ∀ t, b (dilate t y) = a (dilate t x)) :
    ∃ e : G.Embedding T, ∀ A (x : G A), b (e x) = a x := by
  choose f hf using @lift
  have distf {A} (x y : G A) : dist (f x) (f y) = dist x y := by
    refine tendsto_nhds_unique (hb _ _) ?_
    simpa only [hf] using ha x y
  have ext {A} {x y : T A} (h : ∀ t, b (dilate t x) = b (dilate t y)) : x = y := by
    apply dist_eq_zero.mp
    refine tendsto_nhds_unique (hb ..) ?_
    simp [h]
  have time {A} (x : G A) : b (f x) = a x := by simpa using hf x 1
  refine ⟨⟨f, distf, ?_, ?_, ?_, ?_, ?_⟩, fun _ x => time x⟩
  · intro A; apply ext; intro t; rw [hf]; simp
  · intro A B e x; apply ext; intro t
    rw [hf, ← G.act_dilate, ← T.act_dilate, b.map_act, a.map_act, hf]
  · intro A x t
    have rkf (x : G A) : rk (f x) = rk x := by rw [← b.rk_map, time, a.rk_map]
    apply dist_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [BTMetric.dist_shift_right_sq, distf, rkf, rkf, T.mass, ← G.mass A,
      ← BTMetric.dist_shift_right_sq, dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  · intro A B h x y; apply ext; intro t
    rw [hf, ← G.sum_dilate, ← T.sum_dilate, b.map_sum, a.map_sum, hf, hf]
  · intro A B x y; apply ext; intro t
    rw [hf, ← G.mul_dilate, ← T.mul_dilate, b.map_mul, a.map_mul, hf, hf]

open Arith

/-- Lift any old local embedding into an embedding on generic flags with
target the Tits system. The row source and place are otherwise arbitrary. -/
public theorem liftOldTits [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}]
    {R : Arith} [Full R] [HaveCanSpec] {v : R.Place}
    {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D]
    {F : RowFun C R.B} {G : RowFun C D}
    {T : LMS D} (t : T.TitsSystem)
    (old : (v.system.pull F).Embedding (T.pull G)) :
    ∃ e : (R.generic.pull F).Embedding (t.space.pull G),
      ∀ A (x : R.generic.pull F A), t.solar (e x) = old (v.canSun x) := by
  let a₀ := v.canSun.pull F
  let a : (R.generic.pull F).Solar (T.pull G) := {
    toFun := fun x => old (a₀ x)
    dist_zero := fun x => (old.dist_zero _).trans (a₀.dist_zero x)
    dist_le := fun x y => (old.dist_map ..).le.trans (a₀.dist_le x y)
    map_shift := by intros; rw [a₀.map_shift, old.map_shift]
    map_act := by intros; rw [a₀.map_act, old.map_act]
    map_sum := by intros; rw [a₀.map_sum, old.map_sum]
    map_mul := by intros; rw [a₀.map_mul, old.map_mul]
  }
  apply lift_dir a (t.solar.pull G)
  · intro A x y
    simp only [a, old.dist_map]
    exact v.canSpec.tendsto_ratio x y
  · intro A
    change ∀ x y : t.space (G.row A), Tendsto
      (fun r => dist (t.solar (dilate r x)) (t.solar (dilate r y)) / r)
      atTop (𝓝 (dist x y))
    intro x y
    simp only [t.eval]
    rw [← t.iso.dist_eq x y]
    exact (t.iso x).tendsto_ratio (t.iso y) 0 0
  · intro A x
    obtain ⟨y, hy⟩ := t.iso.surjective (a.dir x)
    refine ⟨y, fun r => ?_⟩
    change t.solar (dilate r y) = a (dilate r x)
    rw [t.eval, hy]
    exact a.laws.dir_ray ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections
