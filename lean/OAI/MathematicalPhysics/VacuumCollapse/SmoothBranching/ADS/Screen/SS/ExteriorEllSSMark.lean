module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllSSOps

/-!
# Obstruction pairing

Bulk integral against the gauge variation of a relative motion, over
spatial exterior. There is no contribution from the finite-radius boundary
because of the choice of representatives, even with inhomogeneous
boundary conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK

section

variable [Zoom]

structure MarkWorks (p : Pilot) (w : ℝ) : Prop where
  converges {f : Ten} {q} :
    RegAF w f → BoundAF w 0 2 q f → ∀ v,
    LimZ Filter.atTop (toll p f v) (mark p f v)
  price {f : Ten} {q} :
    RegAF w f → BoundAF w 0 2 q f → ∀ {v} {b : ℝ},
    (∀ r : K, 7 ≤ r → ∀ n, Price b (r^3 * charge p f (L p (Y v)) (ring r n))) →
    Price b (mark p f v)
  annuls {h} {q} :
    TenOK w h → BoundAF w 0 0.8 q h → ∀ v, mark p (A p h) v = 0
  lifts {I R : Type} [Reps I R] {s : Set I} {f : I → Ten} {q} :
    (∀ i ∈ s, RegAF w (f i) ∧ BoundAF w 0 2 q (f i)) →
    LiftsOn (Function.uncurry f) (s ×ˢ extAF w) →
    LiftsOn (Function.uncurry (fun i => mark p (f i))) (s ×ˢ Set.univ)
  congr {f g} : Set.EqOn f g (extAF w) → mark p f = mark p g
  add {f g : Ten} {q} :
    RegAF w f → BoundAF w 0 2 q f → RegAF w g → BoundAF w 0 2 q g →
    mark p (f+g) = mark p f + mark p g
  linear {f : Ten} {q} :
    RegAF w f → BoundAF w 0 2 q f →
    (∀ c : K, mark p (c • f) = c • mark p f) ∧
    (∀ v v', mark p f (v + v') = mark p f v + mark p f v') ∧
    ∀ (c : K) v, mark p f (c • v) = c * mark p f v
  turn {f : Ten} {q} :
    RegAF w f → BoundAF w 0 2 q f →
    ∀ z v, mark p (turnTen z f) v = mark p f (rot z v)

end

class MarkTheory : Prop where
  works : ∀ [Zoom] {p : Pilot} {w : ℝ}, Okay p w → MarkWorks p w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS
