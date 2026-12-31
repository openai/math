module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.StageOps
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.PulseStage
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# WKB scenes

Scene wrappers for the short plane and far cone WKB. Joint estimates
in an auxiliary parameter `p : P`, e.g., the frequency variable. All
the seat-uniform formulas use lift zero.

* `Sheets`: in each chart centered at a vertex, in the short plane
  patch (varying with the bearing). Transport there uses the foot of
  perpendicular on the ray as base. The long cone patch near center
  compares to it by a `Warp` (`bridge`).
* `FansFar`: on either long cone half away from the vertex.
  Transport base radius a fixed short distance.

The bounds on transport solutions only require estimates of data,
source, at the parameter in question. Along a long ray, we only need
them from the base radius through the evaluation radius.
Parallel rules for continuity with respect to seat through standard
jets in parameter-space and spatial variables jointly (`Both`).

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Pulse
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Zoom Bench
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4

/-! ## Transport primitives -/

namespace Front

variable (p : Front)

/-- Integration along the ray starting `τ x` units of flow time back. -/
def along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : X → ℝ) (f : X → E) (x : X) : E :=
  ∫ s in (-τ x)..0, f (p.flow x s)

/-- Transport constant data. The supplied datum is the mass-normalized
field on the starting section. -/
def start (S : Co) (τ : X → ℝ) (a : H) : Fabric :=
  p.play S (p.along τ (p.twist S)) (fun _ => a)

/-- Solve forced transport with zero data at the section. -/
def send (S : Co) (τ : X → ℝ) (q : Fabric) : Fabric :=
  let θ := p.along τ (p.twist S)
  p.play S θ (p.along τ (p.postmark S θ q))

end Front

local notation "N" => V 3

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ## Sheets -/

def sheetTime (w : N) (x : X) : ℝ := (x ⬝ᵥ ray w) / 2

section Plane

variable [Zoom] [Depth] [Bench]

def screenCo : Hy (Lot → Seat → N → Co) :=
  fun a t => Prism.planeTensor (useKit a t) (lift0 t)

/-- Plane coframe for a parameter-dependent family of bearings `n`. -/
def sheetCo : Hy ((P → N) → Lot → Seat → P → Co) :=
  fun n a t j => screenCo a t (n j)

def sheetStart : Hy ((P → N) → Lot → Seat → (P → H) → P → Fabric) :=
  fun n a t data j => (sheet (dir (n j))).start (sheetCo n a t j)
    (sheetTime (dir (n j))) (data j)

def sheetSend : Hy ((P → N) → Lot → Seat → (P → Fabric) → P → Fabric) :=
  fun n a t q j => (sheet (dir (n j))).send (sheetCo n a t j)
    (sheetTime (dir (n j))) (q j)

def sheetPath : Hy ((P → N) → Lot → Seat → P → X → X) :=
  fun n a t j => into (useKit a t) (lift0 t) (n j)

def sheetRot : Hy ((P → N) → Lot → Seat → P → Co) :=
  fun n a t j z => ((patch a t).planeM (n j) (sheetPath n a t j z))⁻¹ * (patch a t).M z

/-- Plane-coframe estimates and exact transport laws. -/
structure OnSheet (a : Hy Lot) (t : Hy Seat) (n : Hy (P → N)) (p : Hy P)
    (z : Hy X) : Prop where
  sturdy : Sturdy subp 1 1 (sheetCo n a t) p z
  ride : Ev ((sheet (dir (n p))).Ride (sheetCo n a t p) z)
  co : Both (seats a) (sheetCo n a) t p z
  close : Cell subp (R r z) (recoil (R r z)) (fun j => sheetCo n a t j - 1) p z
  one (i : Ix) :
    Cell subp (R r z) (recoil (R r z) / R r z)
      (fun j => lowerOne (sheetCo n a t j) i) p z
  static {data : Hy (P → H)} {A : Hy ℝ} (hd : AllJetAt subp A data p) :
    Cell subp (R r z) (A * recoil (R r z) / R r z)
      (fun j => TOp (sheetCo n a t j) (Profile.U (dir (n j))) (fun _ => data j)) p z
  start {data : Hy (P → H)} {A : Hy ℝ} (hd : AllJetAt subp A data p) :
    Pulse.Joint subp A (sheetStart n a t data) p z ∧
    Cell subp (R r z) (A * recoil (R r z))
      (fun j y => sheetStart n a t data j y - tt (dir (n j)) *ᵥ data j) p z ∧
    Ev (TT (dir (n p)) (sheetStart n a t data p z) ∧
      tt (dir (n p)) *ᵥ
        TOp (sheetCo n a t p) (Profile.U (dir (n p))) (sheetStart n a t data p) z = 0)
  send {q : Hy (P → Fabric)} {A : Hy ℝ}
      (hq : ∀ y : Hy X, Ev (y ∈ nook) → Pulse.Joint subp A q p y) :
    Pulse.Joint subp A (sheetSend n a t q) p z ∧
    Cell subp (R r z) (A * R r z) (sheetSend n a t q) p z ∧
    Ev (TT (dir (n p)) (sheetSend n a t q p z) ∧
      tt (dir (n p)) *ᵥ
        TOp (sheetCo n a t p) (Profile.U (dir (n p))) (sheetSend n a t q p) z =
      tt (dir (n p)) *ᵥ q p z)
  start_both {data : Hy (Seat → P → H)} (hd : Arrives (seats a) data t p) :
    Both (seats a) (fun u => sheetStart n a u (data u)) t p z
  send_both {q : Hy (Seat → P → Fabric)}
      (hq : ∀ y : Hy X, Ev (y ∈ nook) → Both (seats a) q t p y) :
    Both (seats a) (fun u => sheetSend n a u (q u)) t p z

structure SheetBridge (a : Hy Lot) (t : Hy Seat) (n : Hy (P → N)) (p : Hy P)
    (z : Hy X) : Prop where
  warp : Ev (Warp (cloth a t) (sheetCo n a t p) (sheetRot n a t p) 1 (sheetPath n a t p) z)
  mem : Ev (sheetPath n a t p z ∈ nook)
  path : Cell subp (R r z) ((R r z)^3) (fun j y => sheetPath n a t j y - y) p z
  rot : Cell subp (R r z) (recoil (R r z)) (fun j => sheetRot n a t j - 1) p z
  path_both : Both (seats a) (sheetPath n a) t p z
  rot_both : Both (seats a) (sheetRot n a) t p z

structure Sheets (a : Hy Lot) (t : Hy Seat) (n : Hy (P → N)) (p : Hy P) : Prop where
  short {z : Hy X} : Ev (z ∈ nook) → OnSheet a t n p z
  bridge {z : Hy X} : Ev (z ∈ center (useKit a t) (lift0 t)) → SheetBridge a t n p z

end Plane

/-! ## Cone patch and far solve -/

def atRadius (h : Half) (x : X) (u : ℝ) : X :=
  put h (s h x) u (bearing h x)

section Cone

variable [Zoom] [Depth] [Bench]

/-- Coframe properties for the main patch. -/
structure OnPatch (a : Hy Lot) (t : Hy Seat) (z : Hy X) : Prop where
  sturdy {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (p : Hy P) :
    Sturdy subp (R r z) (tail r z) (fun _ => cloth a t) p z
  arrives : Arrives (seats a) (cloth a) t z
  ride {h : Hy Half} (hz : Ev (OnCone h r z)) : Ev ((fan h).Ride (cloth a t) z)
  anchored : Ev (Anchored (useKit a t).g (pole (useKit a t))
    ((useKit a t).vertex (lift0 t)).L⁻¹ (patch a t).ψ (patch a t).M (cloth a t) z)

/-- Far solve base radius. -/
def stationRadius : Hy ℝ := η / 32

def farHalf : Hy (Lot → Seat → Half → Set X) :=
  fun a t h => {z ∈ patchSet a t | stationRadius ≤ ρ z ∧ |s h z| ≤ stationRadius/100}

def farPath : Hy (Half → X → Set X) :=
  fun h z => atRadius h z '' (Icc stationRadius (ρ z))

def fanTime : Hy (Half → X → ℝ) :=
  fun h x => h.sign * (ρ x - stationRadius)

def fanSend : Hy (Lot → Seat → Half → (P → Fabric) → P → Fabric) :=
  fun a t h q j => (fan h).send (cloth a t) (fanTime h) (q j)

structure FansFar (a : Hy Lot) (t : Hy Seat) (h : Hy Half) (z : Hy X) : Prop
    extends OnPatch a t z where
  cone : Ev (OnCone h r z)
  scale : R r z ≐[subp] 1
  path : Ev (∀ y ∈ farPath h z,
    y ∈ farHalf a t h ∧ bearing h y = bearing h z ∧ ρ y ≤ ρ z ∧ s h y = s h z)
  send {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {p : Hy P} {q : Hy (P → Fabric)} {A : Hy ℝ}
      (hq : ∀ y : Hy X, Ev (y ∈ farPath h z) →
        Pulse.Joint subp (A / tail r y ^ 3) q p y) :
    Pulse.Joint subp (A / tail r z) (fanSend a t h q) p z ∧
    Ev (TT (bearing h z) (fanSend a t h q p z) ∧
      tt (bearing h z) *ᵥ TOp (cloth a t) (s h) (fanSend a t h q p) z =
      tt (bearing h z) *ᵥ q p z)
  send_both {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {p : Hy P} {q : Hy (Seat → P → Fabric)}
      (hq : ∀ y : Hy X, Ev (y ∈ farPath h z) → Both (seats a) q t p y) :
    Both (seats a) (fun u => fanSend a u h (q u)) t p z

end Cone

/-! ## Contract -/

class SceneTheory : Prop where
  scene_patch [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]
      {a : Hy Lot} (ha : Sweep a) {t : Hy Seat} (ht : Ev (t ∈ seats a))
      {z : Hy X} (hz : Ev (z ∈ patchSet a t)) :
    OnPatch a t z
  scene_sheets [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]
      {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {a : Hy Lot} (ha : Sweep a) {t : Hy Seat} (ht : Ev (t ∈ seats a))
      {n : Hy (P → N)} {p : Hy P} (hn : AllJetAt subp 1 n p) (hm : Ev (n p ∈ bearings)) :
    Sheets a t n p
  scene_far [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]
      {a : Hy Lot} (ha : Sweep a) {t : Hy Seat} (ht : Ev (t ∈ seats a))
      {h : Hy Half} {z : Hy X} (hz : Ev (z ∈ farHalf a t h)) :
    FansFar a t h z

end Pulse
end

namespace Sweep
open SmoothBranching SmoothBranching.Rig
export Pulse.SceneTheory (scene_patch scene_sheets scene_far)
end Sweep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
