module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key.PortControlPayload
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PortScope
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Device
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key

open scoped Names

open_stabilization_methods

/-!
# Playback through a full chamber

Macro response in the pinned laser solve. The smooth part of the
response is actually played by the seam operator, pinned (zero
tape), with the requested twist. Also specified are

* the singular piece in each diamond (`Visit`);
* compatibility of the controller with full readings on incoming rays;
* the through-wave drive relative to the requested smooth force, on
  the exterior.

We only need certain outputs at the two probes for real and imaginary
parts separately.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open SmoothBranching.Stab.Laser.Ray Branching.Stab.Port SmoothBranching.Stab.Port SmoothBranching.Stab.Port.Control Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances

local notation "G" => Ground (Ten ℝ)

variable {θ : Turf} {n : ℕ}

/-- Key at a station, after specifying fleet, zone, scale. -/
def station (s : Show θ) (f : Fleet n) (D : Set (V 4)) (scale : Scale) : Key :=
  ⟨n, f, D, s.u.uncurry, (s.scene.env s.u).uncurry, scale⟩

variable (K : Key) (s : Show θ)

/-- Through-wave long reading. -/
def readLong (a : Song θ) (i : Fin K.count) (l : Label) : ℝ :=
  s.portRead a (K.fleet.sky i l)

/-- A twisted full torus force of subpower size. -/
structure Twined (z : Hy ℂ) (F : Hy (Cx G)) : Prop where
  profile : Ev (∀ w, Ha.Profile ⊤ (F w))
  shift : Ev (∀ w t, (F w) (t + K.fleet.P) = (F (w * z)) t)
  jets (w : Hy ℂ) (x : Hy (V 4)) :
    ‖w‖ ≲ 1 → x 0 ≲ 1 → AllJetAt K.ω.sub 1 (F w).uncurry x

/-- One real channel of a broadcast. -/
structure Channel
    (δ r : Hy ℝ) (dev : Fin K.count → Hy Device)
    (h : Fin K.count → Hy ℝ) (F : Hy G) (y : Fin K.count → Hy (Label → ℝ))
    (a : Hy (Song θ)) (p : Fin K.count → Hy MeanFn) (Z : Fin K.count → Hy (Label → ℝ)) :
    Prop where
  visit (i : Fin K.count) :
    K.Visit i (15 * K.fleet.L) δ r F.uncurry a.u.uncurry (p i) (Z i)
  reads (i : Fin K.count) :
    Ev (∀ l ∈ duty δ r,
      Sky.Reads K.fleet.g (fun t => (s.slots t).frame) (s.portVary a)
        (K.fleet.sky i l) (K.readLong s a i l))
  demand (i : Fin K.count) :
    Ev (Device.Demands (dev i) (h i) δ r (Z i)
      (y i + K.readLong s a i + K.readShort i (p i)))
  force_on (i : Fin K.count) :
    Ev (∀ x ∈ K.zone ∩ K.fleet.exterior, ∀ l, K.fleet.On i .out l x →
      a.force.uncurry x - F.uncurry x = K.emission i (Z i) x)
  force_off : Ev (∀ x ∈ K.zone ∩ K.fleet.exterior,
    (∀ i k l, ¬ K.fleet.Echo i k .out l x) →
    a.force.uncurry x = F.uncurry x)

variable [Tracks]

structure Broadcast
    (δ r : Hy ℝ) (dev : Fin K.count → Hy Device)
    (z : Hy ℂ) (h : Fin K.count → Hy ℝ) (F : Hy (Cx G))
    (y : Bool → Fin K.count → Hy (Label → ℝ))
    (song : Hy (Cx (Song θ)))
    (p : Bool → Fin K.count → Hy MeanFn)
    (Z : Bool → Fin K.count → Hy (Label → ℝ)) :
    Prop where
  shift : Ev (Cx.map (Song.shift s.P 1) song = z • song)
  plays : Ev (∀ w, s.Plays (song w))
  drive : Ev (∀ w, (song w).drive = Drive.accel (song w).force)
  slices (w : Hy ℂ) :
    ‖w‖ ≲ 1 → s.slice 0 (song w) ≲g[K.ω.sub, stGauge θ θ.mid] 1
  force : K.Twined z (Cx.map (Drive.force.comp Song.drive) song)
  channel (b : Bool) :
    let w : ℂ := if b then -Complex.I else 1
    K.Channel s δ r dev h (F w) (y b) (song w) (p b) (Z b)

open scoped SmoothBranching.Cx in
/-- Macro playback. If the contour calls for the border, we may add an
actuator force correction (still subpower). -/
def Playback (δ r : Hy ℝ) (dev : Fin K.count → Hy Device)
    {d : ℕ} (lamp : Hy (Pole.Emitter d)) (border : Bool)
    (z : Hy ℂ) (h : Fin K.count → Hy ℝ) : Prop :=
  ∀ (F : Hy (Cx G)), K.Twined z F →
    ∀ (y : Bool → Fin K.count → Hy (Label → ℝ)),
      (∀ b i, Offset K.ω.sub (y b i)) →
    ∃ (song : Hy (Cx (Song θ)))
      (p : Bool → Fin K.count → Hy MeanFn)
      (Z : Bool → Fin K.count → Hy (Label → ℝ)) (c : Hy (Cx (V d))),
      K.Broadcast s δ r dev z h (F + lamp.send K.fleet.P z c) y song p Z ∧
      (border = false → Ev (c = 0)) ∧ ‖c‖ ≲[K.ω.sub] 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key
