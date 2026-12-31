module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasBasic
import Mathlib.Analysis.Calculus.Deriv.Comp -- internal
import Mathlib.Analysis.Calculus.Deriv.AffineMap

-- internal

/-!
# Local short-path condition

At a point of an arbitrary domain, local closedness and a quantitative
short-path condition, as used in smooth extension arguments.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology

set_option autoImplicit false

namespace Whitney

abbrev span01 : Set ℝ := Icc 0 1

theorem zero_in : (0 : ℝ) ∈ span01 := left_mem_Icc.mpr zero_le_one
theorem one_in : (1 : ℝ) ∈ span01 := right_mem_Icc.mpr zero_le_one

/-- A path on the unit interval, with speed controlled by endpoint distance.
No injectivity requirement. -/
structure Arc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (L : ℝ) (x y : E) where
  path : ℝ → E
  vel : ℝ → E
  start : path 0 = x
  finish : path 1 = y
  mem : MapsTo path span01 s
  deriv : ∀ t ∈ span01, HasDerivAt path (vel t) t
  speed : ∀ t ∈ span01, ‖vel t‖ ≤ L * dist x y

end Whitney

variable {d : ℕ}

/-- Locally compact with short paths at a point.

Each relative neighborhood contains a compact relative neighborhood,
any two points in which can be connected shortly in the former. -/
structure RoundAt (s : Set (X d)) (x : X d) : Prop where
  basis : ∀ v ∈ 𝓝[s] x, ∃ K ∈ 𝓝[s] x, IsCompact K ∧ K ⊆ s ∩ v ∧
    ∃ L, 0 ≤ L ∧ ∀ a ∈ K, ∀ b ∈ K, Nonempty (Whitney.Arc (s ∩ v) L a b)

/-- Local short-path condition in manifold charts. -/
def Atlas.RoundAt (M : Atlas d) (p : M) : Prop :=
  ∀ c ∈ M.charts, p ∈ c.dom → StableAttractors.RoundAt c.box (c.coord p)

namespace Whitney

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set E} {x y : E}

theorem seg_arc (hs : segment ℝ x y ⊆ s) : Nonempty (Arc s 1 x y) := /-impl-/
  ⟨AffineMap.lineMap x y, fun _ => y-x,
    AffineMap.lineMap_apply_zero .., AffineMap.lineMap_apply_one ..,
    fun _t ht => hs (by rw [segment_eq_image_lineMap]; exact ⟨_, ht, rfl⟩),
    fun _ _ => AffineMap.hasDerivAt_lineMap ..,
    fun _ _ => by rw [one_mul, ← dist_eq_norm, dist_comm]⟩

theorem Arc.map {L A B : ℝ} {f : E → F} {v : Set F}
    (a : Arc s L x y) (hL : 0 ≤ L) (hm : MapsTo f s v)
    (hd : ∀ z ∈ s, DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ A)
    (hxy : dist x y ≤ B * dist (f x) (f y)) :
    Nonempty (Arc v (A * (L * B)) (f x) (f y)) := /-impl-/ by
  refine ⟨f ∘ a.path, _, congrArg f a.start, congrArg f a.finish, hm.comp a.mem,
    fun t ht => (hd _ (a.mem ht)).1.hasFDerivAt.comp_hasDerivAt t (a.deriv t ht), fun t ht => ?_⟩
  have h := (hd _ (a.mem ht)).2
  rw [mul_assoc, mul_assoc]
  exact ((fderiv ℝ f _).le_opNorm _).trans (mul_le_mul h
    ((a.speed t ht).trans (mul_le_mul_of_nonneg_left hxy hL))
    (norm_nonneg _) ((norm_nonneg _).trans h))

end Whitney

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
