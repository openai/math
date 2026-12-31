module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Walk

/-!
# Half-amplitude kernel

On both sets of rays from PRS III. This auxiliary propagator has good
control including starting-time derivatives; it can also be used on
tails traversed in a single chamber without switching coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open WJ Stab.Laser.Ray Micro Ultra Set

open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace Site

variable (s : Site) (b : Bool) (i : UnitID)

/-- Generator at proper phase. -/
def halfRate (y : V 4) :=
  let l := s.mint.lc b
  LC.rate (l y).a (LC.divA l y) (l y).b (s.way.k b y)

/-- Half-amplitude propagator, starting at `r`, ending at `t`. -/
def halfU (l : Label) (r t : ℝ) :=
  ampAlong (fun v => s.halfRate b (s.way.place b i l v)) r t

def Corridor (l : Label) (t : ℝ) : Prop :=
  s.way.Pass b i l t ∧ i.age t < 6 * s.H i ∧
    (b = i.origin → Way.L / 100 < |s.way.zoomTime i t|)

end Site

namespace Control.Light

class HalfAPI : Prop where
  ode {w : Theater} : w.Online → Ev (∀ b i l r t,
    (∀ u ∈ uIcc r t, w.site.Corridor b i l u) →
    HasDerivAt (fun v => w.site.halfU b i l v t)
      (-(w.site.halfU b i l r t * w.site.halfRate b (w.site.way.place b i l r))) r)
  cd {w : Theater} : w.Online → Ev (∀ b i l r t,
    (∀ u ∈ uIcc r t, w.site.Corridor b i l u) →
    ContDiffAt ℝ ∞ (fun p : Label × ℝ × ℝ => w.site.halfU b i p.1 p.2.1 p.2.2) (l, r, t))
  jet {w : Theater} {b : Bool} {i : Hy UnitID} {l : Hy Label} {r t : Hy ℝ} :
    w.Online → Ev ((r : ℝ) ≤ t) → Ev (∀ u ∈ uIcc (r : ℝ) t, w.site.Corridor b i l u) →
    SmoothJetAt w.scale.sub (Real.exp (-0.99 * (t - r)))
      (fun p : Label × ℝ × ℝ => w.site.halfU b i p.1 p.2.1 p.2.2) (l, r, t)

/-! ## For use in exterior playback -/

/-- Further conclusions from identifying through-rays with the rays
for the calibrated equation. -/
structure RayAligned (s : Site) : Prop where
  vel {p l t} (h : Clear s p l t) :
    let y := place s p l t
    s.way.velocity p.c y = (s.mint.lc p.c y).vel (grad (s.carrier ∘ putAt p.c) y)
  denom_ne {p l t} (h : Clear s p l t) : denom s p.c (place s p l t) ≠ 0

/-- The thermal input to playback. -/
class HeatAPI : Prop where
  lit {w : Theater} : w.Online → Ev (Walk w.site) →
    Lit w ∧ Ev (Loops w.site) ∧ Ev (RayAligned w.site)

end Control.Light

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
