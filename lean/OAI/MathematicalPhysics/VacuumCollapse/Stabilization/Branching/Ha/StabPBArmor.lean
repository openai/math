module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBCore
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Guard
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cipher
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Across
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Stable settings at a periodic station (Ha2–5)

Alongside damping and frequency control, we ask that the auxiliary
equations C and X have no nonzero past solution obeying an exponential
bound with rate `-4`. This criterion, together with transport estimates,
will yield exponential stability. In E, as for metric stability (`Guard`),
we use the homogeneous-inflow problem on the expanding chamber.

* `ArmorI`, `ArmorE`: the stability conditions.
* `HallI`, `HallE`: setting and field admissibility.
* `Fort`: both chambers, with field equations, zero allocator output,
  and overlap relation.

Further hypotheses (especially regularity level, validity of the turf
parameters, lower bound on period) are supplied separately as needed.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Ha

open Set Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground
open scoped ENat

local notation "G" => Ten ℝ

def Scene.Armored (s : Scene) (u : Ground G) (K : Set (V 3)) (c : Shop) : Prop :=
  ∀ a (w : Ground (Vec ℝ)),
    w.Class 2 (Iic 0) → c.FitsOn (Iic 0) w →
    (∀ t ≤ 0, ∀ x ∈ K, s.aux a u w t x = 0) →
    (∃ B, ∀ t ≤ 0, Phase.gauge 32 (w.pair t) (B * Real.exp (-4 * t))) →
    ∀ t ≤ 0, w t = 0

structure ArmorI (θ : Turf) (west : Setup) (u : Ground G) (P : ℝ) : Prop where
  damped : west.shrink.Damped P u ki
  zephyr : ∃ ν < (1.1 : ℝ) / θ.S, Gear.Zephyr P ν (met u) ki
  stable : west.shrink.Armored u ki shopI

structure ArmorE (θ : Turf) (east : Setup) (ξ : Slots ℝ) (r : ℝ) (v : Ground G) (P : ℝ) :
    Prop where
  guard : Guard θ east ξ r v P
  stable : (east.expand ξ).Armored v (ke r) (shopE r)

structure HallI (west : Setup) (u : Ground G) (k : ℕ∞) (P : ℝ) : Prop where
  setup : west.RightI k P
  profile : Profile k u
  periodic : Function.Periodic u P
  good : ∀ t x, x ∈ ki → Reduced.Good (u t x)
  out : Outflow (met u) (Icc 0.112 0.133)

structure HallE (east : Setup) (ξ : Slots ℝ) (r : ℝ) (v : Ground G) (k : ℕ∞) (P : ℝ) :
    Prop where
  studio : StudioE east ξ r v k P
  profile : Profile k v
  periodic : Function.Periodic v P

structure Fort (θ : Turf) (i e : Setup) (ξ : Slots ℝ) (r : ℝ) (u v : Ground G)
    (k : ℕ∞) (P : ℝ) : Prop where
  cipher : Cipher i e k P
  hallI : HallI i u k P
  hallE : HallE e ξ r v k P
  armorI : ArmorI θ i u P
  armorE : ArmorE θ e ξ r v P
  west_eq : ∀ t x, x ∈ ki → i.shrink.F u t x = 0
  pair : Pairing e ξ r u v
  out_zero : (e.expand ξ).output v = 0

/-! ## Regularized auxiliary machine

Related to `Scene.realMach`. Used in applying stability theory; not needed
in the definitions of stability conditions.
-/

open Branching.WJ SmoothBranching.WJ
open EAlg.Reduced (Param)

def Aux.wind (a : Aux) (s : Setup) (Z : Ground (Param × Jet1 G)) : Machine Ix where
  lc := a.lc Z
  choice := .actual
  damp := 0
  k := 0
  delay := a.delay s Z

def Scene.windState (s : Scene) (γ : ℕ) (u : Ground G) :
    Ground (Param × Jet1 G) :=
  fun t x => ((clip γ).env s u t x, clipValue γ (u t x), (u.j1 t x).2)

/-- Machine of the auxiliary equation (with the same clipping of local
state values as in the metric equation). -/
def Scene.auxMach (s : Scene) (γ : ℕ) (a : Aux) (u : Ground G) : Machine Ix :=
  a.wind s.setup (s.windState γ u)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
