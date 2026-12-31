module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabField
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Param
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Mold
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill

/-!
# The wedge extension (Fill): red compatibility condition

In the laser argument we first build approximate solutions in an outflow
wedge, then continue through a small rim (Hn2). We will use high-order Picard
to do this fill. The continuous obstructions that would occur on the whole
chamber are absent on this support; at high order we even have strict thermal
gain, with bridges excluded.

Here is an input interface for the first construction. Roughly:

* On the upper side of the red-ray patch we can work with very regular
  proxies, agreeing even outside the actual wedge.
* In the actual wedge (on that side), we have much more. Subtracting out an
  aligned first-order template leaves a small error at the very high
  regularity, which also extends with this smallness.
* Wedge geometry is defined using coordinates close to reference ones
  (we use an aligning map `Z`, current → reference).
* All this data is also available for the nilpotent variations.

The Error here uses the first-order guide arc in **reference** coordinates;
in particular we correct for the motion of the ray.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set SmoothBranching.Ultra SmoothBranching.Wedge
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

set_option genSizeOf false
set_option genInjectivity false

/-- Chosen rim. It will be a refinement in the sense of `Mold.Refines`. -/
class Rim where
  rim : Cal.Env → Mold

export Rim (rim)

/-- Linear uncurrying, e.g. to project the field of a band. -/
def flatten {E : Type*} [AddCommGroup E] [Module ℝ E] :
    Ground E →ₗ[ℝ] (V 4 → E) where
  toFun := Ground.uncurry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Strict upper side of the level-`-1` red barrier. -/
def Upper (m : Mold) (c : View) (x : V 4) : Prop :=
  c.ρ x * (m.hi + -1 - c.ρ x ^ m.δ) < c.v x

variable {a : ℕ} [Keys] {e : Cal.Env} {E : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A high regularity bound away from the ray, including off the wedge. -/
def NearAway (R : Ref a) (u : Arc e (V 4 → E)) (r : ℝ) (j : ℕ) : Prop :=
  ∀ p : Hy (Cue e), Ev (‖p‖ < r) →
  ∀ x : Hy (V 4), Ev (rad (sp x) ≤ 0.134) →
    (¬ dist (sp x) (R.s (x 0)).ray.1 ≺ 1) →
      JetAt pulse.poly j 1 (u.fn p) x ∧
      ∀ s : Sting e, s.Good → JetAt pulse.poly j 1 (u.grad p s) x

namespace Helmet

/-- For convenience leave one shared small scale: the error fields here are
bounded in jets on this scale, which also absorbs quadratic errors. -/
structure Data (e : Cal.Env) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  δ : ℝ
  err : Hy ℝ
  Z : Hy (Cue e → V 4 → V 4)
  ξ : Hy (Cue e → V 4 → V 4)
  H : Hy (Cue e → V 4 → E)
  proxy : Hy (Cue e → V 4 → E)

variable (R : Ref a) (m : Mold) (u force guide : Arc e (V 4 → E))
variable (c : Hy (Cue e → View)) (k : ℕ) (d : Data e E) (p : Hy (Cue e))

/-- The nilpotent companion error field only needs spacetime estimates at
the given parameter and twist. -/
structure Nil (z : Hy ℂ) (i : OKey e) (r : Hy ℝ) (h v : Hy (Cx (V 4 → E))) : Prop where
  le : d.err ≲ r
  lt : r ≺ pulse.σ
  twist : Ev (∀ w y, h w (y + tx R.P 0) = h (w * z) y)
  patch (w : Hy ℂ) (hw : ‖w‖ ≲ 1) (y : Hy (V 4))
      (hy : Ev (‖(c p).coord y‖ < d.δ)) :
    JetAt .base k r (h w) y ∧ JetAt pulse.poly k 1 (v w) y
  upper : Ev (∀ w y, ‖(c p).coord y‖ < d.δ → Upper m (c p) y →
    u.nil p z i w y = v w y ∧
    (y ∈ m.D (c p) 0 0.2 →
      u.nil p z i w y = h w y + guide.nil p z i w (d.Z p y)))

/-- Certificate at a parameter. Bounds on H and the proxy are only needed
in a small fixed ray patch, but they cross both sides of the red barrier.
On the upper side the proxy is the actual field, and in a buffer there (in
the actual wedge) H codes the difference from the first-order template.

Here H and ξ are presented as functions of the **current** points, while
the first-order template uses the guide at **reference** points. -/
structure Here : Prop where
  close : Close R (c p)
  frame : Ev (c p = ⟨R.r, R.view.coord ∘ d.Z p⟩)
  opens : Ev (IsOpenMap (d.Z p))
  timeZ : Ev (∀ y, d.Z p (y + tx R.P 0) = d.Z p y + tx R.P 0)
  timeH : Ev (Function.Periodic (d.H p) (tx R.P 0))
  timeξ : Ev (Function.Periodic (d.ξ p) (tx R.P 0))
  shift (y : Hy (V 4)) :
    JetAt .base k pulse.σ (fun z : Cue e × V 4 => d.Z z.1 z.2 - z.2) (p, y)
  source (y : Hy (V 4)) :
    JetAt .base k d.err (Function.uncurry force.fn) (p, y)
  patch (y : Hy (V 4)) (hy : Ev (‖(c p).coord y‖ < d.δ)) :
    JetAt .base k d.err (Function.uncurry d.H) (p, y) ∧
    JetAt .base k d.err
      (fun z : Cue e × V 4 => z.2 - d.Z z.1 z.2 - d.ξ z.1 z.2) (p, y) ∧
    JetAt pulse.poly k 1 (Function.uncurry d.proxy) (p, y)
  upper : Ev (∀ y, ‖(c p).coord y‖ < d.δ → Upper m (c p) y →
    u.fn p y = d.proxy p y ∧
    (y ∈ m.D (c p) 0 0.2 →
      u.fn p y = d.H p y + guide.fn p (d.Z p y) +
        fderiv ℝ (guide.fn 0) (d.Z p y) (d.ξ p y)))
  nil (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) :
    ∃ (r : Hy ℝ) (h v : Hy (Cx (V 4 → E))), Nil R m u guide c k d p z i r h v

structure Fit (r : ℝ) : Prop where
  small : 0 < d.δ
  sq : pulse.σ * pulse.σ ≲ d.err
  lt : d.err ≺ pulse.σ
  origin : Ev (d.Z 0 = id ∧ d.ξ 0 = 0 ∧ d.H 0 = 0)
  here (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) :
    Here R m u force guide c k d p

end Helmet

/-- High extension compatibility of a laser arc near the ray. -/
def Helmet (R : Ref a) (m : Mold) (u force guide : Arc e (V 4 → E))
    (c : Hy (Cue e → View)) (r : ℝ) (k : ℕ) : Prop :=
  ∃ d, Helmet.Fit R m u force guide c k d r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill
