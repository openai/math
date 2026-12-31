module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APILow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieRay

/-!
# Current and response optics

Exact formulas used in ADS Xray.

* A unit ray source at `(y,a)` (point and unit spatial covector)
  yields the spectral fields `j` (current) and `echo` (response).
  `reach` is the kernel of the response before final band restriction.
* For an event we also include the tile weight, sign, and possible reflection.
  In `signed`, the sign is always taken in coordinates of the tile, i.e.
  at the reflected point if the event has a flip.
* `OpticsAPI` asks for the real structure, continuity, band and testing identities,
  for either the actual background or an empty one.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

open Ultra Micro RM Years Action
open scoped Matrix

namespace RayBG

/-- Empty-background ingredients. -/
def clear [Period] [RawKit] : RayBG :=
  ⟨fun _ => 1, opEmpty⟩

variable [Period] [RawKit] [TieSym]

/-- Unweighted current. -/
def j (b : RayBG) (k : ℝ) (y : ESU) (a : S2) : RawField :=
  rayCurrent k y (b.solder y) (b.dir y a)

/-- Unweighted response. -/
def echo (b : RayBG) (s : Tile) (k : ℝ) (y : ESU) (a : S2) : RawField :=
  rayTie s k (b.solder y) y (b.cov y a)

/-- Kernel of the unweighted response before final band restriction. -/
def reach (b : RayBG) (s : Tile) (k : ℝ) (x y : ESU) (a : S2) : Ix.State → ℂ :=
  bridge s k (b.solder y) x y (b.cov y a)

end RayBG

variable [Request] [Design]
section

variable [Moment] [Horizon]

def Event.signed (e : Event) (y : ESU) : ℝ :=
  e.weight y * smoothSign e.k (e.turn y)

variable [RawKit] [TieSym]

omit [RawKit] in
theorem Event.response_eq (e : Event) (b : RayBG) (y : ESU) (a : S2) :
    e.response b y a =
      e.signed y • e.turnRaw (b.echo e.tile e.k (e.turn y) (e.turnAngle y a)) := by
  rw [Event.response]
  rfl

/-- Exact optics properties at one event. -/
structure Optics (e : Event) (b : RayBG) : Prop where
  -- Unweighted current
  j_per : Per (b.j e.k)
  j_cont : Continuous (Function.uncurry (b.j e.k))
  j_finite (y a) : FinSupp (b.j e.k y a)
  j_real (y a) : cbar (b.j e.k y a) = b.j e.k y a
  j_range (y a) : ∃ v, cut e.k v = b.j e.k y a
  j_test (y a v) : cbra (b.j e.k y a) v =
    jLow (b.solder y) (b.dir y a) ⬝ᵥ toFn (projectConn (cut e.k v)) y
  j_flip (hf : e.flip = true) (y a) :
    b.j e.k y a = -e.turnRaw (b.j e.k (e.turn y) (e.turnAngle y a))

  -- Unweighted response
  echo_per : Per (b.echo e.tile e.k)
  echo_cont : Continuous (Function.uncurry (b.echo e.tile e.k))
  echo_finite (y a) : FinSupp (b.echo e.tile e.k y a)
  echo_real (y a) : cbar (b.echo e.tile e.k y a) = b.echo e.tile e.k y a
  echo_range (y a) : ∃ v, cut e.k v = b.echo e.tile e.k y a
  reach_per : Per (b.reach e.tile e.k)
  reach_per_right (x) : Per (b.reach e.tile e.k x)
  reach_cont :
    Continuous (fun z : ESU × ESU × S2 => b.reach e.tile e.k z.1 z.2.1 z.2.2)
  echo_test (y a v) : cbra (b.echo e.tile e.k y a) v =
    ∫ x, b.reach e.tile e.k x y a ⬝ᵥ toFn (cut e.k v) x ∂cylVol

  -- Event tests
  signed_per : Per e.signed
  signed_cont : Continuous e.signed
  current_turn (y a) {v} (hv : FinSupp v) :
    e.current b y a v = e.signed y •
      (jLow (b.solder (e.turn y)) (b.dir (e.turn y) (e.turnAngle y a))
        ⬝ᵥ toFn (projectConn (e.turnRaw v)) (e.turn y))
  current_test (y a v) : e.current b y a (cut e.k v) =
    e.signed y • cbra (b.j e.k (e.turn y) (e.turnAngle y a)) (e.turnRaw v)
  response_per : Per (e.response b)
  response_cont : Continuous (Function.uncurry (e.response b))
  response_real (y a) : cbar (e.response b y a) = e.response b y a
  response_finite (y a) : FinSupp (e.response b y a)
  response_range (y a) : ∃ v, cut e.k v = e.response b y a
  response_test (y a v) : cbra (e.response b y a) v = e.signed y •
    ∫ x, b.reach e.tile e.k x (e.turn y) (e.turnAngle y a)
      ⬝ᵥ toFn (cut e.k (e.turnRaw v)) x ∂cylVol
  probe_per : Per (e.probe b)
  probe_cont (v) : Continuous (fun z : ESU × S2 => e.probe b z.1 z.2 v)

end

class OpticsAPI [Scene] [Mosaic] [Stage] [Kit] [RawKit] [TieSym] : Prop where
  actual : Ev (∀ [Horizon], ∀ e ∈ events, Optics e .actual)
  clear : Ev (∀ [Horizon], ∀ e ∈ events, Optics e .clear)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
