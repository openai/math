module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBArmor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge

open Stabilization

/-!
# Exhaustion modulo changes of coordinates, from a fixed-gauge result

Input to IV.C assembly. We assume a reference with the auxiliary
exponential stability mechanism; **no** full stability of the
reduced equation on metric variations. Suppose at a nearby station
we have a classification for solutions of the reduced equation
(with gauge imposed), small at lower regularity, into representatives
of the given regularity. Then every sufficiently close competitor is
equivalent to one of these representatives.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

/-- Field and settings (at any of the nearby stations including
the base). Globally admissible extension with gauge calibrated
globally. -/
structure Station (m γ : ℕ) (P r : ℝ) (e : Setup) (u : U) : Prop where
  hall : HallE e 0 r u m P
  ready : Ready γ univ u
  na : e.na = 0
  gauge : (e.expand 0).C u = 0
  vacuum : Vacuum u

/-- At the reference only. -/
structure Armor (θ : Turf) (P r : ℝ) (e : Setup) (u : U) : Prop where
  valid : θ.Valid
  damped : (e.expand 0).Damped P u (ke r)
  zephyr : ∃ ν < (1.1 : ℝ) / θ.S, Gear.Zephyr P ν (met u) (ke r)
  stable : (e.expand 0).Armored u (ke r) (shopE r)

set_option synthInstance.maxSize 2048 in
structure Close (m : ℕ) (e₀ : Setup) (u₀ : U) (δ : ℝ) (e : Setup) (u : U) : Prop where
  keys : e₀.Keys e
  sheet : Score m ((e.expand 0).sheet - (e₀.expand 0).sheet) δ
  field : Iso m univ (u - u₀) δ

/-- A competitor already in gauge, in particular satisfying the
reduced equations (i.e., residual agrees with the station's, even
beyond the exterior, where the common extension need not be
vacuum). -/
structure Fixed (k γ : ℕ) (P : ℝ) (e : Setup) (u : U) (ε : ℝ) (v : U) : Prop where
  candidate : Candidate k P u v
  ready : Ready γ univ v
  gauge : (e.expand 0).C v = 0
  eqn : (e.expand 0).F v = (e.expand 0).F u
  size : Iso k univ (v - u) ε

class API : Prop where
  exhausts {m γ : ℕ} {P r : ℝ} {e₀ : Setup} {u₀ : U} {θ : Turf}
    (lo : 500000 ≤ m) (hi : m ≤ θ.S)
    (station : Station m γ P r e₀ u₀)
    (armor : Armor θ P r e₀ u₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {e u},
      Station m γ P r e u → Close m e₀ u₀ δ e u →
      ∀ {R : Set U},
      (∀ v, Fixed (m - 2000) γ P e u ε v → v ∈ R ∧ Profile m v) →
      Exhausts m P u₀ δ e u R

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge
