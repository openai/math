module

public import OAI.NumberTheory.Langlands.BlochKato.CurveBasic

/-!
# Criterion for a transverse tilt: gesture

Paper 9 SW:X6 (method modified, incl. sequential relay). At a phase we see a
finite set of slots, each contributing a curve `m j` times a score `base j`
(with optional score clipping). We can use a gesture to select new ray targets,
one score at each ray. The targets are given in two flats through zero in the
score space, `front` and `back`, each parametrized by weighted Euclidean
coordinates indexed by `I`. A gesture has two parts:

* The slot scores have coordinates `start j` in the front flat. Their combination
  with curve weights can first be changed, in the front flat, to goal vectors
  depending on ray.
* We may additionally *relay* into the back flat by adding a nonnegative pulse
  `h` times a fixed vector in it, provided there is enough agreement. The two
  flats must match on the full lines through:
  - the goal vectors at all rays where pulse value or curvature is nonzero;
  - the start vectors at all slots whose curve has nonzero energy pairing with
    the pulse.

Cost: squared Dirichlet displacement calculated in coordinates.
Local, pointwise, open condition-free; flat data may depend on phase.
In the energy bound, clipping slot scores incurs an explicit additive penalty
to square root of cost.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

structure Gesture (M : Mesh) (X J : Type) where
  I : Type
  [finite : Fintype I]
  weight : I → ℝ
  front : (I → ℝ) → X
  back : (I → ℝ) → X
  start : J → I → ℝ
  goal : I → Curve M
  h : Curve M
  echo : I → ℝ

attribute [instance] Gesture.finite

namespace Gesture

open scoped RealInnerProductSpace

variable {I J X : Type} {M : Mesh}

/-- Flat through zero. -/
structure Flat [Fintype I] [Dist X] [Zero X]
    (w : I → ℝ) (u : (I → ℝ) → X) : Prop where
  zero : u 0 = 0
  sq (x y) : dist (u x) (u y) ^ 2 = ∑ i, w i * (x i - y i)^2

variable (g : Gesture M X J)

/-- Goal vector at a ray. -/
def aim (s : M.Index) (i : g.I) : ℝ := (g.goal i).eval s.val

/-- Slot scores. -/
def base (j : J) : X := g.front (g.start j)

/-- Final ray targets. -/
def final (s : M.Index) : X :=
  if g.h.eval s.val = 0 then g.front (g.aim s)
  else g.back (g.aim s + g.h.eval s.val • g.echo)

/-- Cost (not halved) with given slot curves. -/
def cost [Fintype J] (m : J → Curve M) : ℝ :=
  ∑ i, g.weight i * ‖(g.goal i + g.echo i • g.h) - ∑ j, g.start j i • m j‖ ^ 2

/-- Matching at two points (implies agreement on a whole line in a CAT(0) cone). -/
def Agree (x : g.I → ℝ) : Prop :=
  g.front x = g.back x ∧ g.front (-x) = g.back (-x)

structure Valid [Dist X] [Zero X] (m : J → Curve M) : Prop where
  front : Flat g.weight g.front
  back : Flat g.weight g.back
  nonneg (s : M.Index) : 0 ≤ g.h.eval s.val
  aim (s : M.Index) : (g.h.eval s.val ≠ 0 ∨ g.h.curv s ≠ 0) → g.Agree (g.aim s)
  start (j : J) : ⟪m j, g.h⟫ ≠ 0 → g.Agree (g.start j)

/-- Pointwise criterion for tilting from slot scores to ray targets,
with cost at most `twice`. -/
def Allows [Fintype J] [Dist X] [Zero X] (m : J → Curve M)
    (x : J → X) (y : M.Index → X) (twice : ℝ) : Prop :=
  ∃ g : Gesture M X J, g.Valid m ∧ g.base = x ∧ g.final = y ∧ g.cost m ≤ twice

section

variable [Dist X] [Zero X]

theorem Flat.nonneg [Fintype I] {w : I → ℝ} {u : (I → ℝ) → X} (h : Flat w u) (i : I) :
    0 ≤ w i := by
  classical
  let e : I → ℝ := fun j => if j = i then 1 else 0
  simpa [h.sq, e, apply_ite] using sq_nonneg (dist (u e) (u 0))

variable [Fintype J] {m : J → Curve M} {g}

theorem Valid.cost_nonneg (hg : g.Valid m) : 0 ≤ g.cost m :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hg.front.nonneg _) (sq_nonneg _)

theorem Allows.nonneg {x : J → X} {y : M.Index → X} {twice : ℝ}
    (h : Allows m x y twice) : 0 ≤ twice := by
  obtain ⟨g,hg,_,_,h⟩ := h
  exact hg.cost_nonneg.trans h

end
end Gesture
end OAI.NumberTheory.Langlands.BlochKato
