module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistSetup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitLeg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitScales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic

-- internal

/-!
# Calibration targets (ELens.5)

The specifications for the guide output by the planner and its
link to the desired harmonic kick. Calibration is of the low
physical metric in turned Fermi coordinates: pure first-screen
derivatives (orders ≥1) of the screen gradient of its uu component.
Interface: `Focused`. Used along with
`WaistEst` and `HollowEst`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

public section
noncomputable section

open scoped TensRing

open Ep Ribbon

-- Computation barrier for the large cardinality below

private opaque opaqueNat (n : ℕ) : {m : ℕ // m = n} := ⟨n, rfl⟩

/-- Number of annular modes used for high calibration jets.
Taylor to this order beats the initial inverse-width losses on
the aperture radius. -/
def modes [Epoch] : ℕ := (opaqueNat (1000000 * (txJ + 1))).val

theorem modes_eq [Epoch] : modes = 1000000 * (txJ + 1) :=
  (opaqueNat (1000000 * (txJ + 1))).property

/-- Christoffel with lowered index. -/
@[expose] def lc (g : X 4 → Mat 4) (x : X 4) (a b c : Fin 4) :=
  (1/2 : ℝ) * (pd b g x c a + pd c g x b a - pd a g x b c)

lemma raise_lc (g : X 4 → Mat 4) (x : X 4) (a b c : Fin 4) :
    christ g x a b c = ∑ k, (g x).inv a k * lc g x k b c := /-impl-/ by
  unfold christ lc
  tens_ring

lemma lower_lc {g : X 4 → Mat 4} {x : X 4} (h : (g x).det ≠ 0) (a b c : Fin 4) :
    lc g x a b c = ∑ k, g x a k * christ g x k b c := /-impl-/ by
  tens_ring [raise_lc g x, Mat.mm_inv_sum h]

@[expose] section

/-- Pure first-screen derivative of order j+1, at zero, of `Leg.grad`. -/
def harmonic [Epoch] (l : Leg) (j : ℕ) : X 2 :=
  if j < txJ then ((j+1).factorial : ℝ) • Leg.fromC (star (l.kick (j+1))) else 0

/-- Accessories witnessing optical qualities of a tube.
Everything local is in MASTER coordinates centered at bend time. -/
structure Focus where
  /-- rotation used to match the leg frame -/
  O : Mat 2
  /-- guide affine speed du/ds -/
  a : ℝ → ℝ
  /-- reference speed for targets -/
  a0 : ℝ
  /-- regular coordinates adapted to ruling rays, (U,Y₁,Y₂,...) -/
  aim : X 4 → X 4
deriving Inhabited

/-- Point on Fermi axis. -/
def ax (u : ℝ) := X.cons u (0 : X 3)

/-- Covariant acceleration on axis: ∇_u (a ∂_u). -/
def accel (g : X 4 → Mat 4) (a : ℝ → ℝ) (u : ℝ) : X 4 :=
  deriv a u • axis (X 4) 0 + a u • (fun i => christ g (ax u) i 0 0)

namespace Focus

variable (F : Focus) (b : Tube) (Q : Fields)

/-- Low metric in turned Fermi coordinates. -/
def low : X 4 → Mat 4 :=
  b.gX F.O + b.pX F.O Q

/-- Reference trajectory, in master coordinates. -/
def guide (u : ℝ) : X 4 :=
  b.mapX F.O (ax u)

/-- Corresponding frame: velocity, screen pair, normalized ruling pole. -/
def face (u : ℝ) : Mat 4 :=
  let J := jac (b.mapX F.O) (ax u)
  Mat.tp ![F.a u • (J.tp 0), J.tp 1, J.tp 2, -(F.a u)⁻¹ • (J.tp 3)]

def U (x : X 4) : ℝ := F.aim x 0

def Y (x : X 4) : X 2 := xx (F.aim x)

/-- j-th pure derivative of the (1,i) screen Hessian entry there. -/
def Hess (j : ℕ) (i : Fin 2) (u : ℝ) : ℝ :=
  pds (List.replicate (j+1) (tx 0)) (pd (tx i) (F.low b Q)) (ax u) 0 0

end Focus

variable [Epoch]

/-- Target for `ℓ^j Hess`; kick convention is at aperture, here converted to waist units. -/
def goal [Cur] (F : Focus) (l : Leg) (h : ℝ) (j : ℕ) (u : ℝ) : X 2 :=
  (2 / F.a0 * Shutter.W shutter u * (waist h / aperture h)^j) • harmonic l j

/--
The shutter range on which calibration is used. Includes a buffer beyond ±7.5r.
-/
def Active (u : ℋ ℝ) : Prop :=
  Ev (|u| ≤ 7.7 * shutter)

/-- Guide, frame and calibration requirements on the axis at u. -/
structure FocusedAt (F : ℋ Focus) (b : ℋ Tube) (Q : ℋ Fields)
    (l : ℋ Leg) (h : ℋ ℝ) (u : ℋ ℝ) : Prop where
  a_pos : Ev (0 < F.a u)
  speed : K.g.Sym ⊤ F.a u (fun _ => H.val ^ (0.0001 : ℝ)) 1
  speed_deriv : K.Bd 0 (deriv F.a u)
  speed_diff : K.g.Dom (F.a u - F.a0) shutter
  /-- Rotated frame matches the kick design. -/
  face : K.g.Dom (F.face b u - l.frame (Shutter.V shutter u)) shutter
  null : H.Bd (-4) (F.low b Q (ax u) 0 0)
  /-- Lowered covariant acceleration in low metric. -/
  geod (k : Fin 4) : H.Bd (-4) (
    F.a u * lc (F.low b Q) (ax u) k 0 0 + deriv F.a u * F.low b Q (ax u) k 0)
  calibration (j : ℕ) (i : Fin 2) : j < modes →
    K.Bd 0 (waist h ^ j * F.Hess b Q j i u - goal F l h j u i)
  /-- Host acceleration tracks the turn (error sensitive to taper
  at entrance, for the capture argument). -/
  force : K.g.Dom
    (accel (b.gX F.O) F.a u - Shutter.W shutter u • ixt 0 l.turn 0)
    (waist h + Shutter.T shutter (waist h) u ^ 2)

/-- Geometry of the rulings and host at u. -/
structure Sheet (F : ℋ Focus) (b : ℋ Tube) (u : ℋ ℝ) : Prop where
  /-- Reading on rulings; unturned Fermi coordinates here. -/
  rides (s : ℋ ℝ) : (¬ K.Lo 0 s) →
    Ev (let z := ixt u 0 s
        let x := b.emb z
        F.U x = u ∧ F.Y x = F.Y (F.guide b u) ∧
          jac (F.aim ∘ b.emb) z 0 = Pi.single 0 1)
  /-- Host shape and transverse Fermi identity in turned coordinates. -/
  waist : Ev (let g := b.gX F.O
              let m := g (ax u)
              m 0 3 = -1 ∧ m 3 3 = 0 ∧
              (∀ i j, m i (tx j) = if i = tx j then 1 else 0) ∧
              ∀ k i j, i ≠ 0 → j ≠ 0 → christ g (ax u) k i j = 0)
  /-- Only big component allowed in host connection along u on the non-u basis:
  maps screen to ruling. -/
  spin (i k : Fin 4) : i ≠ 0 → (k ≠ 3 ∨ i = 3) →
    K.Bd 0 (christ (b.gX F.O) (ax u) k 0 i)
  /-- Transverse Hessian of host uu, up to subpower error. -/
  tide (i j : Fin 4) : i ≠ 0 → j ≠ 0 →
    K.Bd 0 (
      let g := b.gX F.O
      let x := ax u
      let C s := fun k => christ g x k 0 s
      pd j (pd i g) x 0 0 - 2 * (g x).bil (C i) (C j))

/--
Calibration and geometry of the guide provided by the planner.
`inc` is the independently specified incident pose (at the master
origin time). The host of the tube may differ negligibly from what
was used to select `inc`, e.g., in the application, tracing nice vs raw.
-/
structure Focused (F : ℋ Focus) (b : ℋ Tube) (Q : ℋ Fields)
    (l : ℋ Leg) (inc : ℋ (Ray.Phase 3)) (h : ℋ ℝ) : Prop where
  a0 : K.Mag 0 F.a0
  at_shutter {u} : Active u → FocusedAt F b Q l h u
  entrance : Ev (F.guide b (-7.5 * shutter) = Ray.event 0 inc)
  tangent : Ev ((F.face b (-7.5 * shutter)).tp 0 =
    Ray.vel (b.base.g (F.guide b (-7.5 * shutter))) 0 inc.2)
  sheet {u} : Active u → Sheet F b u
  aim {x : ℋ (X 4)} : (¬ K.Lo 0 (x - Ray.event 0 inc)) →
    K.g.Drift 2 F.aim x (fun _ => 1) 1 ∧ K.Mag 0 (jac F.aim x).det
  turn : K.Lo 0 l.turn

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
