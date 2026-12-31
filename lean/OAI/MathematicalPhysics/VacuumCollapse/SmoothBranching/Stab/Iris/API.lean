module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.IVPigmentPhase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Tri
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.IVPoleProbe
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Gold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take.IVPoleKite
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Exact passive responses of the bordered laser

At a shrinking station, there are two experiments, as in `Pole.Probe` at
macro scale. Here they have been transferred to the exact linearized
equation. In the sensor experiment we get **both** the sensor response
(exact normalization with fixed smooth receivers) and the incoming
passive-window readings. We record strong convergence of the latter,
through the orders needed when testing the duality partner for joint
illumination. See IV Hm5, Hp1.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Stabilization.Branching Stabilization.Branching.Stab

open Set Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg Bichar SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole Pigment
open scoped Topology FastInstances Weyl.Fast Cx

local notation "G" => Ten ℝ

def metric {θ : Turf} (τ : Take θ) : Met := Reduced.decode ∘ τ.u.uncurry

def incoming {θ : Turf} (τ : Take θ) (s : Song θ) : Sky → ℝ :=
  past (metric τ) τ.u.uncurry s.u.uncurry

/-- Passive approximation order, a margin over that needed to test
smoothed incoming-outgoing products. -/
def level (θ : Turf) := θ.S * 982 / 1000

/-- Level after allowing some derivatives for constructing tests. -/
def fee (θ : Turf) := level θ - 100

variable [Tracks] [Keys] [Base] [Layout] [Plan] [Fill.Rim] [Lamp] (e : Cal.Env)

local notation "b" => Base.show0 e
local notation "l" => Lamp.source e
local notation "α" => Probe.error e.n (Emitter.eps l)

/-- A triple of accelerations localized on the outgoing passive arc. -/
structure Gift (δ : Hy ℝ) (w : Fin e.n × Fin e.n) (T : ℝ)
    (F : Tri.Triple (Ground G)) : Prop where
  lo : Ev (Ha.Profile ⊤ (F .lo))
  mid : Ev (Ha.Profile ⊤ (F .mid))
  hi : Ev (Ha.Profile (fee e.θ) (F .hi))
  support (i) (U : Set (V 4)) (op : IsOpen U)
      (sub : Pigment.track (b).site.i (Layout.spot e (.win w)) T ⊆ U) :
    Ev (Ha.footprint (F i) ⊆ U)
  duration (i) : Ev (∀ t, (b).P + T + 1 < |t| → F i t = 0)
  jet (x : Hy (V 4)) : Tri.At pulse δ (fee e.θ) (fun i => (F i).uncurry) x

/-- Passive geometry, up to and including the future exit point used
for outgoing packet tests. -/
structure Glass (δ : Hy ℝ) (τ : Hy (Take e.θ)) : Prop where
  small : δ ≺[pulse.sub] 1
  lower : Ev (pulse.a ≤ δ)
  track (i : Passive e.n) :
    ∃ v : Hy (V 4 → G),
      ∀ x ∈ Pigment.track (b).site.i (Layout.spot e i) (Layout.duration e i),
        Tri.Halo pulse δ (level e.θ)
          (Tri.trio (b).u.uncurry v τ.u.uncurry) x

/-- The real component through one passive window: strong
approximation of the incoming phase. -/
structure WindowRead (δ : Hy ℝ) (τ : Hy (Take e.θ))
    (i : Fin e.n) (s : Hy (Song e.θ)) (p : Fin e.n × Fin e.n) : Prop where
  past_ok {x : Hy Sky} (hx : Near (𝓝 (Layout.spot e (.win p))) x) :
    Ev (PastOK (metric τ) τ.u.uncurry s.u.uncurry x)
  approximation :
    ∃ Z Z' : Hy (Sky → ℝ),
      Tri.Halo pulse δ (level e.θ)
        (Tri.trio Z Z' (incoming τ s)) (Layout.spot e (.win p)) ∧
      (∀ x : Hy Sky, Near (𝓝 (Layout.spot e (.win p))) x → SmoothJetAt .base 1 Z x) ∧
      Ev (|Base.readScale e (.win p) *
        fixedTest (b).site.shell (Layout.extra e (.win p)) Z -
        (if p.1 = i then 1 else 0)| ≤ 2 * α)

/-- Exact passive experiments. -/
structure Trial (δ : Hy ℝ) (τ : Hy (Take e.θ)) (r : Hy (Receiver e.n))
    (z : Hy ℂ) (x : Hy (Pole.Mat e.n)) : Prop where
  glass : Glass e δ τ
  border : Ev (τ.Border z l)
  sensor (i : Fin e.n) :
    ∃ (s : Hy (Cx (Song e.θ))) (c : Hy (Cx (V e.n))),
      Ev (τ.Fly z ((l).send τ.P z c) s ∧
        (∀ w, r.read (s w).u = Pi.single i w.re) ∧
        ‖c - ideal τ.P (l).eps z x i‖ ≤ 2 * α) ∧
      ∀ p, WindowRead e δ τ i (s 1) p
  packet {p : Fin e.n × Fin e.n} {T : ℝ} (dur : T = Layout.duration e (.win p))
      {t : Hy ℝ} (ht : Ev (|t| ≤ 2)) {F : Tri.Triple (Ground G)}
      {δ' : Hy ℝ} (small : δ' ≺[pulse.sub] 1) (lower : Ev (pulse.a ≤ δ'))
      (gift : Gift e δ' p T F)
      (pack : Pigment.Packet pulse b (Layout.extra e (.win p)) T
        (Base.sendScale e (.win p) * t) (F .lo)) :
    ∃ (s : Hy (Cx (Song e.θ))) (c : Hy (Cx (V e.n))),
      Ev (τ.Kite z (Probe.prompt τ.P T (F .hi) z + (l).send τ.P z c) s ∧
        ‖c - Cx.single (Pi.single p.2 t)‖ ≤ 2 * α)

variable [FixM] [Requested]

/-- Fixed sensors serve throughout the disk of gains, the calibration
parameter family and the pole window. -/
class API : Prop where
  trial {e : Cal.Env} (he : Requested.valid e) :
    ∃ (δ : Hy ℝ) (r : Hy (Receiver e.n)), Ev r.Good ∧
      (e.n ≠ 0 → ∀ (p : Hy (Cue e)), Ev (‖p‖ < 4.5) → Ev (p.1.1 = 1) →
        ∀ (z : Hy ℂ), Ev (Pole.Window (Base.show0 e).P z) →
        Trial e δ (FixM.now e p) r z p.1.2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris
