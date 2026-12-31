module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Own
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.PitWear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Matinee

/-!
# The readings in a run are measurements from these same nodes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]


open Arith Measurements Reel Node Selection

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]

namespace Gala
variable {E : Finset Nat.Primes} {g : Gala B E}
variable {T : PlaceTower} {s : Story.Schedule} {a : Archive B}

variable {U : UFrame ℕ}
variable {K : LabelKit} {σ : Script K} {o : Loom K} {c : Crown U o.proto}

/-- At full house every point used for the T-readings
is the Q-measurement of the node point computed
from the specified raw array. -/
def Encore (h : g.d.U = U) (f : Tailor o c σ) : Prop :=
  ∀ t (p : E), let P := ((f.wear (g.sky h) E).tape.run t).casting p
    (∀ A z, g.Recall p (Gleam.red p (Rack.slot o c t A) z) (P.anchor A z)) ∧
    (∀ i, g.Recall p (f.sample i t) (P.sample i)) ∧
    (∀ i r, g.Recall p ((f.shot i t).glimpse p r.val) (P.shot i r))

namespace Valid

lemma request (hg : g.Valid s T a) (full : g.FullHouse)
    (h : g.d.U = U) {A : Stock U} {x : Grant A} {v}
    (hs : x.Sailed E U.f v) (hl : x.Listed) {y}
    (hy : (g.sky h).Projected E x y) (p : E) {t : ℝ} (ht : 0 ≤ t) :
    g.Recall p (x.glimpse p t) ((g.A.prime p).canSun (dilate t y)) := by
  subst U
  exact hg.recall_flag full hs hl hy p ht


set_option backward.isDefEq.respectTransparency.types false in
lemma anchored (hg : g.Valid s T a) (full : g.FullHouse)
    {A : Stock g.d.U} {v} {z : ℝ} {y}
    (hs : (Grant.warmer A z).Sailed E g.d.U.f v)
    (hy : g.dial.Radiate E A z y) (p : E) :
    g.Recall p (Gleam.red p A z) ((g.A.prime p).canSun y) := by
  have r := hg.recall_flag full hs (Grant.listed_warmer A z) hy.projected p zero_le_one
  change g.Recall p (Gleam.red p A (1*z)) _ at r
  simpa using r

variable [TestAPI]

lemma recall_zero (hg : g.Valid s T a) (full : g.FullHouse)
    (p : E) (A : Stock g.d.U) :
    g.Recall p (Gleam.base p A) 0 := by
  have z : (g.A.prime p).canSun (0 : g.A.R.generic (g.dial.rig.row A)) = 0 :=
    dist_eq_zero.mp (((g.A.prime p).canSun.dist_zero _).trans (dist_self _))
  rw [← red_zero]
  exact z ▸ hg.anchored full (Grant.sailed_zero ..) (hg.broadcasts.hot_zero A) p

theorem encore (hg : g.Valid s T a) (full : g.FullHouse)
    (h : g.d.U = U) {f : Tailor o c σ} (w : f.Ready T E s) :
    Encore h f := by
  subst U
  intro t p _
  refine ⟨fun A z => ?_,fun i => ?_,fun i r => ?_⟩
  · have l := c.tendsto_inertia w.on (o.grid.part t A)
    exact hg.anchored full (Grant.sailed_warmer _ _ _ z l) (hg.broadcasts.line w.on _ z) p
  · exact hg.recall full (w.afford p.2 i t) (w.sampled hg.broadcasts p.2 i t)
  · exact hg.recall_flag full (w.sailed i t) (w.listed i t) (w.filmed hg.broadcasts i t) p r.prop

end Valid
end Gala
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
