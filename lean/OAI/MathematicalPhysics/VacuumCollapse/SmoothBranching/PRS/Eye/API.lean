module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye.Read
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksStageBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs

/-!
# Geometry at spherical and stirred stations: interface

PRS I.B.5 and I.E.1, for the path in I.K. We work in shrinking
coordinates on each side. A spherical station passes the gentle
and central cone tests (at sufficiently large horizon distances).
The first variation of angular wind suffices to establish north-south
for stirred stations if this variation points like a height gradient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Sphere Cyl
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- The two components of a horizon reading in an EF panel frame. -/
def framed (κ : ℝ) (v : SO → ℝ) (Z : SO → V 2) (g : SO) : V 2 :=
  (-(2 * κ)⁻¹) •
    (fun j => fderiv ℝ (fun ξ => v (g * SO.r ξ)) 0 (Pi.single j 1)) - Z g

def cut (S : Box) (i : Bool) : ℝ × ℝ :=
  (-S.lag i (S.p.c i), S.p.c i)

class API : Prop where
  gentle {S : Box} {n : ℕ} (H : S.High 20)
    (hκ : ∀ i, S.p.κ i < 1 / ((n:ℝ) + 5)) :
    Damping.Gentle n S.g

  bare {S : Box} {n : ℕ} (H : S.High 20)
    (hκ : ∀ i, S.p.κ i < 1 / ((n:ℝ) + 5))
    (hc : ∀ i, S.p.c i ≠ -1) :
    Course.Bare n 1 S.g

  ef {S : Box} (H : S.High 20) (h : Fabric)
    (cd : ∀ x ∈ X, ContDiffAt ℝ 3 h x)
    (i : Bool) (v : SO → ℝ) (Z : SO → V 2)
    (ss : ∀ g, (S.panel i).read (met h) (cut S i) g 0 0 = S.a i (cut S i) * v g)
    (sa : ∀ g (j : Fin 2), (S.panel i).read (met h) (cut S i) g 0 j.succ.succ =
      S.a i (cut S i) * Z g j)
    (g : SO) :
    (SO.up g)ᵀ *ᵥ read S.g h i (SO.ang g) = framed (S.p.κ i) v Z g

  target {S : Box} (H : S.High 20) (h : Fabric)
    (cd : ∀ x ∈ X, ContDiffAt ℝ 3 h x)
    (goal : ∀ i g, (SO.up g)ᵀ *ᵥ read S.g h i (SO.ang g) = SO.up g 0) :
    GoodRead S.g h

  mix {S : Box} (H : S.High 20) {h k : Fabric}
    (ch : IsCd 3 h) (ck : IsCd 3 k) (rh : GoodRead S.g h) (rk : GoodRead S.g k)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    GoodRead S.g (a • h + b • k)

  neighborhood {S : Box} (H : S.High 20) {h : Fabric}
    (ch : IsCd 3 h) (rh : GoodRead S.g h) :
    ∃ ε > 0, ∀ f k, cdGauge 3 (f - S.g) ε → cdGauge 3 (k - h) ε → GoodRead f k

  stir {S : Box} (H : S.High 20) {n : ℕ}
    (hκ : ∀ i, S.p.κ i < 1 / ((n:ℝ) + 5))
    (hc : ∀ i, S.p.c i ≠ -1)
    {h : Fabric} (ch : IsCd 20 h) (css : ∀ a : ℝ, 0 < a → ∀ x, h (a • x) = h x)
    (rh : GoodRead S.g h) :
    ∃ ε > 0, ∀ (S' : Box), S'.High 20 → cdGauge 20 (S'.g - S.g) ε →
      ∀ k : Fabric, (∀ a : ℝ, 0 < a → ∀ x, k (a • x) = k x) →
        cdGauge 20 (k - h) ε → ∀ t : ℝ, 0 < t → t < ε →
          Course n 1 (S'.g + t • k)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye
