module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RaysSupplement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarTitsAPI
import OAI.NumberTheory.Langlands.LMS.Bend
import OAI.NumberTheory.Langlands.LMS.JointDisplacement
import OAI.NumberTheory.Langlands.LMS.PullMore
import OAI.NumberTheory.Langlands.Tits

/-!
# Supplements on an embedded aggregate

The `RaysSupplement` comparison with generic and joint-law result,
for any embedded LMS in the measured rows.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Balustrade

open Arith LMS MeasureTheory

variable {C : Ac.{0}} [Tensor C] [Rows C] {U : LMS C}
variable {R : Arith} {v : R.Place} {F : RowFun C R.B} [CompletionTheory.{0}]

theorem joint [RevalueAPI.{0}] [HaveSections.{0,0}]
    (e : U.Embedding (v.system.pull F)) [∀ j : v.Eval, j.system.Pure]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Ω → LMS C} [∀ ω, (K ω).Pure] (d : U.Disintegration μ K)
    {ι : Type*} {A : ι → Row C}
    (x y : ∀ j, U (A j))
    {s : Set (ι → Measure ℝ)} (hs : MeasurableSet s) :
    let X := {ω | (fun j => displacement (d.rep (x j) ω) (d.rep (y j) ω)) ∈ s}
    let Y := {z | (fun j => displacement (v.sections.rep (e (x j)) z)
      (v.sections.rep (e (y j)) z)) ∈ s}
    NullMeasurableSet X μ ∧ NullMeasurableSet Y v.law ∧ μ X = v.law Y := by
  have h : e.toGraphRel.Isometric := by
    rintro _ _ _ _ _ rfl rfl
    exact (e.dist_map ..).symm
  exact joint_displacement d (v.sections.toDisintegration.bend F) h x y
    (fun j => e (x j)) (fun j => e (y j)) (fun _ => rfl) (fun _ => rfl) hs

variable [JTheory.{0}] [HaveCanSpec] [Full R] (e : U.Embedding (v.system.pull F))

theorem comparisons (s : U.TitsSystem) (t : (v.system.pull F).TitsSystem) :
    ∃ (a : s.space.Embedding t.space) (b : (R.generic.pull F).Embedding t.space),
      ∀ A (x : s.space A) (y : R.generic.pull F A),
        a x = b y ↔ ∀ r, 0 ≤ r →
          e (s.solar (dilate r x)) = v.canSun (dilate r y) :=
  RaysProblem.Realization.common t e s.solar (v.canSun.pull F)
    (tits_ratio s) (fun x y => v.canSpec.tendsto_ratio x y)

theorem path (s : U.TitsSystem) {A} {f : ℝ → U A}
    (y : R.generic.pull F A)
    (hf : ∀ r, 0 ≤ r → e (f r) = v.canSun (dilate r y)) :
    ∃ x : s.space A, ∀ r, 0 ≤ r → s.solar (dilate r x) = f r := by
  let ξ := (v.canSun.pull F).dir y
  have h r hr : e (f r) = ξ.ray 0 r :=
    (hf r hr).trans ((v.canSun.pull F).laws.dir_ray y r).symm
  have z : f 0 = 0 := by
    apply dist_eq_zero.mp
    rw [← e.dist_map, h _ le_rfl, ξ.ray_zero, e.map_zero, dist_self]
  have geo : IsGeoRay f := by
    intro u t hu ht
    rw [← e.dist_map (f 1), ← e.dist_map (f u),
      h _ zero_le_one, h _ le_rfl, h _ hu, h _ ht]
    exact ξ.isGeoRay 0 hu ht
  obtain ⟨x,hx⟩ := s.iso.surjective (titsEnd f)
  refine ⟨x, fun r hr => ?_⟩
  rw [s.eval, hx, ← z, geo.titsEnd_ray hr]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Balustrade
