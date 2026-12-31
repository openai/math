module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsRaysTransport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalAtlas

/-!
# Geometry at marks and on stripes

Ray and field geometry for the edge patches in the null estimates; also
an exact radial-incidence statement.

Away from the poles we use globally defined functions `su` (sines) to mark
the stripes at the empty cone sheets. The corresponding cosines `cu`
let us distinguish successive zeros. At wall reflection the two signs
interchange.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Action RM Years WGeo.Ray
open scoped Real ContDiff Matrix

def Mark (p : ESU) : Prop := Real.sin p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = -1)

def axis (p : ESU) : ℝ := rad (S3.xyz p.2)

def su (a : Sense) (p : ESU) : ℝ :=
  Real.sin p.1 * ESU.z p - a.val * Real.cos p.1 * axis p

def cu (a : Sense) (p : ESU) : ℝ :=
  Real.cos p.1 * ESU.z p + a.val * Real.sin p.1 * axis p

def nun (a : Sense) (p : ESU) : V 3 :=
  a.val • dir (S3.xyz p.2)

/-- Center with a patch scale. Use polar patches when `axis c ≥ R/100`,
Cartesian otherwise. -/
structure Edge (c : ESU) (R : ℝ) : Prop where
  pos : 0 < R
  top : R ≤ 1
  lo : R ≤ 10 * width c
  hi : width c ≤ 4 * R

def Polar (c : ESU) (R : ℝ) : Prop := R / 100 ≤ axis c

class Stripe : Prop where
  width_nonneg (p : ESU) : 0 ≤ width p
  width_eq_zero (p : ESU) : width p = 0 ↔ Mark p
  nearest (c : ESU) :
    ∃ j : ℤ, dist c (j*π, if 0 ≤ ESU.z c then 1 else -1) ≤ 5 * width c
  width_dist [Request] [Design] [Moment] (p q : ESU) :
    |width p - width q| ≤ 2 * cdist p q
  Z_width (k : ZIdx) (p : ESU) : ‖Z k p‖ ≤ 10 * width p
  su_sq (a : Sense) (p : ESU) : su a p ^ 2 + cu a p ^ 2 = 1
  su_mirror (a : Sense) (p : ESU) : su a (ESU.mirror p) = -su (-a) p
  cu_mirror (a : Sense) (p : ESU) : cu a (ESU.mirror p) = -cu (-a) p
  periodic [Request] [Design] [Moment] (a : Sense) :
    Per (su a) ∧ Per (cu a) ∧ Per (nun a)
  su_dist [Request] [Design] [Moment] (a : Sense) (p q : ESU) :
    |su a p - su a q| ≤ 10 * cdist p q
  nun_dist [Request] [Design] [Moment] (a : Sense) (p q : ESU) :
    axis p * ‖nun a p - nun a q‖ ≤ 10 * cdist p q
  nun_rad (a : Sense) {p : ESU} (hp : 0 < axis p) : rad (nun a p) = 1
  deriv (a : Sense) {p : ESU} (hp : 0 < axis p) (i : Fin 4) :
    Ederiv i (su a) p = cu a p * vecT 1 (-nun a p) i ∧
    Ederiv i (cu a) p = -su a p * vecT 1 (-nun a p) i
  cm (a : Sense) {p : ESU} (hp : 0 < axis p) :
    CmAt ESU ∞ (su a) p ∧ CmAt ESU ∞ (cu a) p ∧ CmAt ESU ∞ (nun a) p
  cost (w : List (Fin 4)) :
    ∃ C : ℝ, ∀ a : Sense, ∀ p : ESU, 0 < axis p →
      axis p ^ w.length * ‖Ederivs w (nun a) p‖ ≤ C ∧
      (∀ i : Fin 4, axis p ^ w.length *
        (|Ederivs (w ++ [i]) (su a) p| + |Ederivs (w ++ [i]) (cu a) p|) ≤ C)
  polar [Request] [Design] [Moment] {c : ESU} {R : ℝ} (h : Edge c R)
    {p : ESU} (hp : cdist p c ≤ 0.001*R) :
    (Polar c R → R/200 ≤ axis p) ∧
    (¬ Polar c R → ∀ a : Sense, R/20 ≤ |su a p|)

structure Aligned [Request] [Design] [Moment] (g : WGeo.Ray.Metric) : Prop where
  vertex (p : ESU) (hp : Mark p) (ht : |p.1| ≤ M ^ (-1.005 : ℝ)) :
    g p = ESU.eta
  vertex_hroot (p : ESU) (hp : Mark p) (s : Sense) (ξ : V 3) :
    hroot (g p) s ξ = rad ξ
  speed (p : ESU) (s : Sense) (ξ : V 3) (hne : ξ ≠ 0) :
    rad (space (rootRay (g p) s ξ)) ≤ 1 + width p
  radial (p : ESU) (hp : Mark p) (s : Sense) (ξ : V 3) (hne : ξ ≠ 0) (t : ℝ) :
    let x := flow g s p.1 t (p.2, ξ)
    ∃ n : S2, s.val • dir x.2 = n.1 ∧ (x.1 = S3.polar t n ∨ x.1 = -S3.polar t n)
  sheet (p : ESU) (hp : 0 < axis p) (a s : Sense) :
    |hroot (g p) s (s.val • nun a p) - 1| ≤ |su a p|
  cross (p : ESU) (hp : 0 < axis p) (a s : Sense) (ξ : V 3) (hne : ξ ≠ 0) :
    ‖s.val • dir ξ - nun a p‖ ^ 2 / 10 ≤
      (vecT 1 (-nun a p) ⬝ᵥ rootRay (g p) s ξ) + |su a p|
  stripe (p : ESU) (s : Sense) (ξ : V 3) :
    ∃ a : Sense, |su a p| * rad ξ ≤ 100 * ‖boosts p (rootCov (g p) s ξ)‖

class RayShape [Request] [Design] [Scene] [Stage] : Prop where
  align : Ev (Aligned bothMetric)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays
