module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.TrainerTraining
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Anchor
public import Mathlib.Tactic.ScopedNS

/-!
# Training the junction anchor

Training interfaces along the stationary pilot feedback. ADS,
“Stationary data and the neutral equations”.

* `Neutral` is an abstract tag for the neutral configuration on
  the **rig** (pilot coordinates); `Alliance` is the training
  contract there.
* `Mask`, `Roads`: chart between the rig and Cartesian space.
  The coordinates differ from the initial moving frame by a tiny
  map (the mask). In particular this lets us re-Gaussianize the
  metric after feedback without changing the stage for the
  neutral problem.
* For `Anchor.Good` (the tag in Cartesian space), retain evidence
  of a trained configuration on some rig. Thus it can be used
  even after many feedback steps when the last rig itself is
  needed (`Traceback`).
* `PolishTheory`: correction for a stationary patch satisfying
  the vacuum equation to high accuracy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc Ultra T.Glide

namespace Trainer
open Anchor (Rack Step ceiling)

variable [Request] [Design] [Forecast]

/-! ## Training on a rig -/

/-- Rig-level training predicate. The last argument is the jump in
rig coordinates (before the Penrose scaling). -/
class Neutral where
  legal [Zoom] (s : Stage) (G : Rest) (w : ℝ) (t : Step) (j : Metric) : Prop

section

variable [Zoom]

/-- A stage with pilot and width eligible for training. -/
structure Eligible (s : Stage) (G : Rest) (w : ℝ) : Prop where
  trains : s.Trains G w
  pos : 0 < w
  bound : w ≤ ceiling s.toParams

/-- Report on the jump: in particular hot vacuum on the indicated sleeve. -/
structure Report (s : Stage) (G : Rest) (w : ℝ) (j : Metric) : Prop where
  adapted : Adapted (100 * w) (sleeve (100 * w)) j
  symm : ∀ y ∈ sleeve (100 * w), (j y).IsSymm
  still : ∀ y ∈ sleeve (100 * w), ∀ a u i, IntK i → j (y + shift4 a u i) = j y
  rev : ∀ y ∈ sleeve (100 * w), revF j y = j y
  price : ∀ y ∈ sleeve (100 * w), Price (s.fy (1.8 * s.cost + 1)) (j y)
  vacuum : ∀ y ∈ sleeve (100 * w),
    EE.Spot.ricci (G.g + j) y = G.lam • (G.g y + j y)

end

class Alliance [Neutral] : Prop where
  report [Zoom] {s G w t j} : Eligible s G w → Neutral.legal s G w t j → Report s G w j
  seed [Zoom] {s G w} : Eligible s G w →
    ∃ j, Neutral.legal s G w .solo j ∧
      ∀ y ∈ sleeve (100 * w), Price (Step.solo.insert s.toParams + s.fy 1) (j y)
  advance [Zoom] {s G w t t' j} : Eligible s G w → Neutral.legal s G w t j → t.Next t' →
    ∃ j', Neutral.legal s G w t' j' ∧
      Anchor.Close (sleeve (100 * w)) (t'.insert s.toParams + s.fy 1) j' j
  move [Zoom] {s G w t j G' w' δ} : Eligible s G w → Neutral.legal s G w t j →
    Eligible s G' w' → 10000 * w ≤ w' →
    t.floor s.toParams - s.fy 1 ≤ δ → δ ≤ s.fy (s.v 231.98) → G.Close G' δ →
    ∃ j', Neutral.legal s G' w' t j' ∧
      Anchor.Close (sleeve (100 * w')) (δ + s.fy (1.1 * s.cost)) j' j

/-! ## Masking the pilot -/

variable [Zoom]

structure Mask where
  enter : K4 → K4
  leave : K4 → K4

/-- Conditions on a coordinate correction (one direction). -/
structure Mask.Map (p : Params) (w : ℝ) (f : K4 → K4) : Prop where
  fixes (y : K4) : y 2 = 0 → f y = y
  into ⦃v : ℝ⦄ : w ≤ v → Set.MapsTo f (sleeve v) (sleeve v)
  adapted : Adapted w (sleeve w) f
  close : ∀ y ∈ sleeve w, Price (p.fy (1.5 * p.cost)) (f y - y)
  shift : ∀ y ∈ sleeve w, ∀ a u i, IntK i → f (y + shift4 a u i) = f y + shift4 a u i
  rev : ∀ y ∈ sleeve w, f (rev y) = rev (f y)

structure Mask.Guard (m : Mask) (p : Params) (w : ℝ) : Prop where
  enter : Map p w m.enter
  leave : Map p w m.leave
  leave_enter : Set.LeftInvOn m.leave m.enter (sleeve w)
  enter_leave : Set.LeftInvOn m.enter m.leave (sleeve w)

end Trainer

namespace Anchor.Rack

open Trainer (Mask)
variable [Request] [Design] [Forecast] [Zoom]

variable (b : Rack)

abbrev stage : Stage :=
  ⟨b.p, b.spine.plane b.spot.pJ, b.spine.flight b.spot.pJ,
   b.clk, b.spot.j.p, b.spot.j.q⟩

abbrev moving : K4 → K4 := b.spine.moving b.spot.pJ

def unmove (z : K4) : K4 :=
  let d := b.stage.toDrift
  let a := (z 0 - d.τ * z 3) / d.ct
  ![a, (z 1 - d.dz * z 3 - d.cz * a) / d.cu, z 2, z 3]

def strip (w : ℝ) : Set K4 :=
  {q | High w (q 2 - b.spot.pJ)}

variable (m : Mask)

/-- Rig to annulus chart coordinates. -/
def forward (y : K4) : K4 := b.spine.moveChart b.spot.pJ (m.enter y)

def backward (q : K4) : K4 := m.leave (b.unmove (b.spine.ungauss b.spot.pJ q))

/-- Rig to Cartesian coordinates. -/
def via (y : K4) : K4 := b.spine.chart (b.forward m y)

def back (c : K × K) (x : K4) : K4 := b.backward m (b.spine.unchart c x)

/-- Bring a Cartesian metric into rig coordinates. -/
def importMetric (g : Metric) : Metric :=
  (b.spine.len ^ 2)⁻¹ • T.Glide.pull g (b.via m)

/-- Charts from the rig at width `v`. -/
structure Roads (v : ℝ) : Prop where
  strip_sub : b.strip v ⊆ b.spine.band
  zone_sub : b.Z v ⊆ b.spine.tube
  forward_into : Set.MapsTo (b.forward m) (sleeve v) (b.strip v)
  backward_into : Set.MapsTo (b.backward m) (b.strip v) (sleeve v)
  backward_forward : Set.LeftInvOn (b.backward m) (b.forward m) (sleeve v)
  forward_backward : Set.LeftInvOn (b.forward m) (b.backward m) (b.strip v)
  forward_close : ∀ y ∈ sleeve v,
    Price (b.p.fy b.p.cost) (b.forward m y - b.spine.moveChart b.spot.pJ y)
  forward_shift : ∀ y ∈ sleeve v, ∀ a u i, IntK i →
    b.forward m (y + shift4 a u i) = b.forward m y + b.moving (shift4 a u i)
  forward_rev : ∀ y ∈ sleeve v, b.forward m (rev y) = rev (b.forward m y)
  via_into : Set.MapsTo (b.via m) (sleeve v) (b.Z v)
  via_eq : ∀ y ∈ sleeve v, ∀ z ∈ sleeve v,
    b.via m y = b.via m z ↔ Deck (b.moving (y - z))
  via_shift : ∀ y ∈ sleeve v, ∀ a u i, IntK i →
    let d := b.moving (shift4 a u i)
    b.via m (y + shift4 a u i) = AxK.shiftT (d 0) (AxK.rot (d 1) (b.via m y))
  via_rev : ∀ y ∈ sleeve v, b.via m (rev y) = AxK.rev (b.via m y)
  forward_rate : ShiftRate (10000 * v) (sleeve v) (b.forward m)
  backward_rate : ShiftRate (10000 * v) (b.strip v) (b.backward m)
  via_rate : ShiftRate (10000 * v) (sleeve v) (b.via m)
  back_rate : ShiftRate (10000 * v)
    {cx | ∃ q ∈ b.strip v, |q 1 - cx.1.1| < 1 ∧ |q 3 - cx.1.2| < 1 ∧ b.spine.chart q = cx.2}
    (Function.uncurry (b.back m))
  forward_det : ∀ y ∈ sleeve v, (T.Glide.jac (b.forward m) y).det ≠ 0
  forward_jac : ∀ y ∈ sleeve v, Price (-(10000 * v)) (T.Glide.jac (b.forward m) y)
  forward_jac_inv : ∀ y ∈ sleeve v, Price (-(10000 * v)) (T.Glide.jac (b.forward m) y)⁻¹
  via_det : ∀ y ∈ sleeve v, (T.Glide.jac (b.via m) y).det ≠ 0
  via_jac : ∀ y ∈ sleeve v, Price (-(10000 * v)) (T.Glide.jac (b.via m) y)
  via_jac_inv : ∀ y ∈ sleeve v, Price (-(10000 * v)) (T.Glide.jac (b.via m) y)⁻¹
  reader : ∃ r : Hy ((Fin 4 → ℝ) → (Fin 4 → ℝ)),
    ∀ x ∈ b.Z v, ∀ X : Hy (Fin 4 → ℝ), Reads x X → ∃ y ∈ sleeve v, b.via m y = x ∧ Reads y (r X)

end Anchor.Rack

/-! ## Pilot and rig -/

namespace Trainer
open Anchor (Cut Oracle Rack Step ceiling Good startWidth)

/-- Station pilot geometry. -/
class PilotTheory [Request] [Design] [Forecast] : Prop where
  valid [Zoom] {b : Rack} :
    b.Valid → b.stage.Valid
  roads [Zoom] {b : Rack} {m : Mask} {w v : ℝ} :
    b.Valid → b.ε ≤ w → w ≤ ceiling b.p → m.Guard b.p w →
    w ≤ v → b.Roads m v

/-- Pilot training width in terms of Cartesian width. -/
def fee [Zoom] (k : Cut) := k.w / 10^12

variable [Request] [Design] [Forecast]

/-- A rig and training evidence for a Cartesian cold-hot pair. -/
structure Evidence [Neutral] [Zoom] (b : Rack) (t : Step) (k : Cut)
    (m : Mask) (G : Rest) (j : Metric) : Prop where
  wide : b.ε ≤ fee k
  eligible : Eligible b.stage G (fee k)
  guard : m.Guard b.p (fee k)
  legal : Neutral.legal b.stage G (fee k) t j
  lam : G.lam = b.spine.len^2 * k.lam
  cold : Set.EqOn (b.importMetric m k.cold) G.g (sleeve k.w)
  hot : Set.EqOn (b.importMetric m k.hot) (G.g + j) (sleeve k.w)

class Traceback [Oracle] [Neutral] : Prop where
  evidence [Zoom] {b : Rack} {t : Step} {k : Cut} :
    b.Valid → Good b t k → ∃ m G j, Evidence b t k m G j

/-- Cartesian training predicate, defined using the rig witness. -/
@[instance_reducible] def oracle [Neutral] : Oracle where
  Good b t k := Anchor.Regular b k ∧ ∃ m G j, Evidence b t k m G j

theorem traceback [Neutral] : @Traceback _ _ _ oracle _ :=
  @Traceback.mk _ _ _ oracle _ (fun _ hk => hk.2)

/-! ## Polish -/

abbrev polishIn (p : Params) := 10 * startWidth p
abbrev polishOut (p : Params) := Anchor.toll * polishIn p

structure Approx [Zoom] (b : Rack) (g : Metric) : Prop where
  rate : Rate (2 * polishIn b.p) (b.Z (polishIn b.p)) g
  symm : ∀ x ∈ b.Z (polishIn b.p), (g x).IsSymm
  toric : ∀ x ∈ b.Z (polishIn b.p), AxK.ToricAt g x
  rev : ∀ x ∈ b.Z (polishIn b.p), AxK.ReversibleAt g x
  close : Anchor.Close (b.Z (polishIn b.p)) (b.p.fy (1.705 * b.p.cost)) g b.spine.gCart
  residual : ∀ x ∈ b.Z (polishIn b.p),
    Price (b.p.fy (b.p.v 234.39)) (EE.Spot.ricci g x - b.lam • g x)

/-- Polishing to exact vacuum. -/
class PolishTheory : Prop where
  polish [Zoom] {b : Rack} {g : Metric} :
    b.Valid → Approx b g →
    ∃ h, Anchor.Patch (2 * polishOut b.p) (b.Z (polishOut b.p)) b.lam h ∧
      Anchor.Close (b.Z (polishOut b.p)) (b.p.fy (b.p.v 234.3)) h g

end Trainer

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.J.Trainer.oracle SmoothBranching.ADS.Ext.J.Trainer.traceback

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
