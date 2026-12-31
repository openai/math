module

import OAI.NumberTheory.Langlands.CAT0Basic
public import OAI.NumberTheory.Langlands.LMS.Embedding
public import OAI.NumberTheory.Langlands.LMSPull
public import OAI.NumberTheory.Langlands.Jensen.Curve
public import OAI.NumberTheory.Langlands.SlideLimit
public import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# Metric and test transfer into the measured image
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Geometry.Langlands Langlands


universe u

variable {C D : Ac.{u}} [Tensor C] [Rows C] [Tensor D] [Rows D]
variable {F : RowFun C D} {S : LMS C} {T : LMS D}

open _root_.Filter Langlands.BLine Langlands.Rack

lemma understudy_displacement (e : S.Embedding (T.pull F)) {A} (x y : S A) :
    displacement (e x) (e y) = displacement x y := by
  apply displacement_eq _ _ (integrable_displacement ..)
  intro s
  rw [callPayoff_displacement, ← e.map_shift, e.gap_map]

lemma understudy_slide (e : S.Embedding (T.pull F)) {A} (x : S A) {f}
    (h : IsGeoLine f) (t) :
    e (slide f x t) = slide (fun r => e (f r)) (e x) t := by
  have g : IsGeoLine (fun r => e (f r)) := by
    intro s t
    rw [e.dist_map,e.dist_map]
    exact h s t
  refine tendsto_nhds_unique ?_ (g.tendsto_interp_slide _ _)
  refine ((e.continuous A).continuousAt.tendsto.comp (h.tendsto_interp_slide x t)).congr' ?_
  filter_upwards with r
  exact (e.isometry A).interp _ _ _

variable {K : Type*} {s : Gens S K} {t : Gens T K}
variable (e : S.Embedding (T.pull F))
    (allPts : ∀ {A x}, x ∈ s A → (fun z => e (x z)) ∈ t (F.row A))

include e allPts

lemma understudy_word {H A x}
    (w : Word H S s (A := A) x) :
    Word H T t (A := F.row A) (fun z => e (x z)) := by
  induction w with
  | var h => exact .var (allPts h)
  | const z => exact .const _
  | act i _ ih => simp_rw [e.map_act]; exact .act (F.rowIso i) ih
  | sum h _ _ ix iy => simp_rw [e.map_sum]; exact .act (F.sumIso h) (.sum (F.same h) ix iy)
  | mul _ _ ix iy => simp_rw [e.map_mul]; exact .act (F.mulIso _ _) (.mul ix iy)
  | shift h _ ih => simp_rw [e.map_shift]; exact .shift h ih

/-- The test in the pre-realization aggregate when testing inputs whose
images are registered. Needs primitive families registered for all
parameters, not just within the test domain. -/
lemma understudy_test [NontriviallyNormedField K] [IsUltrametricDist K]
    {V : Set (BLine K)} (h : Jensen.On T V t)
    {p} (hp : p ∈ V) {A x} (w : Jensen.Expr S (HarmAt p) s x) (y : S A) :
    WPSHAt p (fun z => gap (x z) y) := by
  simp_rw [← e.gap_map _ y]
  exact h.test hp (understudy_word e allPts w) (e y)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
