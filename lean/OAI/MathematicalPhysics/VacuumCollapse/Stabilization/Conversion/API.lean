module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Conversion

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Conversion to ordinary shrinking return data

For the spectral pinning test in paper IV. We do not need an
isomorphism of high spectral spaces. Instead we show that
seam-defect control with cusp bookkeeping in the augmented system
gives ordinary seam-defect control as far as any finite-dimensional
obstruction test is concerned.

Key points:

* The actual Eulerian field of an augmented solution gives an
ordinary solution.
* At zero drive, conversion to ordinary initial data has dense image
even on very regular augmented data. The cusp correction, on
slot-zero data, both depends on a finite jet at the tip and vanishes
on that jet.
* For any twisting drive, conversion of the fault agrees with
conversion at zero drive (difference of solutions). No avoidance
of the tip by sources is required.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Stabilization.Branching

open SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ha Stabilization.Branching.Ha Set
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast SmoothBranching.Cx

variable {θ : Turf}

local notation "H" => Phase (Ten ℝ)

structure Matched (τ : Take θ) (x : Return SymIx) : Prop where
  shop : x.c = shopI
  period : x.P = τ.P
  raw (u) (t) : EqOn (x.m.raw u t) (τ.dF u t) ki

class API [Cusp.Engine] [Tracks] : Prop where
  song {θ : Turf} {τ : Take θ} (basic : τ.Basic)
      {x : Return SymIx} {r} (base : x.Base r) (h : Matched τ x)
      {s : Song θ} (hs : τ.Flows s) (hf : s.force.Per univ) :
    x.Global 32 s.force s.u
  /-- Given a desired fault and a finite-dimensional test, choose an
  augmented fault (at any requested regularity) which will do the job:
  any drive correcting it also corrects an ordinary fault with exactly
  the desired test value. -/
  fault {θ : Turf} {τ : Take θ} (basic : τ.Basic) (ready : τ.Ready)
      {x : Return SymIx} {r} (base : x.Base r) (h : Matched τ x)
      {n : ℕ} {L : H →ₗ[ℝ] V n} (hL : ((x.X 32).op Gauge.ofNorm).mem L)
      {y : Cx H} (hy : (x.X 32).cx.mem y) (ℓ : ℝ) :
    ∃ e, (stGauge θ ℓ).cx.mem e ∧
      ∀ ⦃z : ℂ⦄ ⦃d : Cx Drive⦄ ⦃v⦄, τ.Twists z d →
        (∀ w, τ.Spool (d w).tape) →
        (∀ w, Profile ⊤ (d w).force) →
        (stGauge θ θ.bottom).cx.mem v → τ.fault z v d = e →
      ∃ y', (x.X 32).cx.mem y' ∧ Cx.map L y = Cx.map L y' ∧
        ∃ w, (x.X 32).cx.mem w ∧
          z • w - Cx.map x.A w = Cx.map x.kick (Cx.map Drive.force d) + y'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Conversion
