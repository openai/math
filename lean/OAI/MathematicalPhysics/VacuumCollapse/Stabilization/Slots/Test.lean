module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.CrossBounds
public import OAI.MathematicalPhysics.VacuumCollapse.IVDualBasic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVSquareHub
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Exact slots: pointwise interface for WKB

The small shift happens along a given macroscopic direction, and
`Point` is the analytic background at each shifted cell. Everything
but `h.u` is frozen at the larger scale; `h.u` may change at order
wavelength.

`Sound` is what we need to know about an exact slot solve at one shifted
cell, for one choice of the four probes. It hides the border data,
exposing instead:

* polynomial bounds on every slot;
* support in the chamber (except the singleton slots have the given
  incident waves outside too);
* a stability principle: to show that an actor coefficient is tiny, and
  approximate a slot, it suffices to find a competitor with the right
  support behavior, tiny error in readings and wave residual. This is used
  on the singles and pairs.
* testing for actor coefficients from order two on (test the nonlinear
  source against the given dual waves). If the coefficient is tiny then
  the slot's actor term is tiny too.

The right hand side residual `incoming` is only on singletons: it is
precisely the wave residual of their incident field in the base cell,
allowing an artificial extension outside the chamber while fixing inflow.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open SmoothBranching.Ultra Set SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.WJ Stabilization.Branching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Rig SmoothBranching.Rig.Zoom
open Stabilization.Branching.EAlg.Reduced (Param)
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-- Analytics of a single cell. -/
structure Point [Zoom] (γ : Hy ℕ) (P : Hy ℝ) (h : Hy Cell) : Prop where
  stdP : Std 2 P
  stdScene : Std 2 h.scene
  firm (k : ℕ) : HubLevel k → Ev (Firm γ P h k)
  mild_lc : Mild P ((clip γ).lc h.scene h.u)
  mild_fderiv_C : Mild P (fun t x =>
    fderiv ℝ (clip γ).C (h.scene.envBase t x, h.u.j1 t x))
  mild_fderiv_W : Mild P (fun t x =>
    fderiv ℝ (clip γ).form.resid ((clip γ).state h.scene h.u t x))
  mild_iter_C (n : ℕ) : Mild P (fun t x =>
    iteratedFDeriv ℝ n (clip γ).C (h.scene.envBase t x, h.u.j1 t x))
  mild_iter_W (n : ℕ) : Mild P (fun t x =>
    iteratedFDeriv ℝ n (clip γ).form.resid ((clip γ).state h.scene h.u t x))

local notation "U" => Ground (Ten ℝ)
local notation "σ" => Finset (Fin 4)

/-- Incident wave on singleton slots, zero elsewhere. -/
def one (w : Fin 4 → U) (S : σ) : U :=
  ∑ i : Fin 4, if S = {i} then w i else 0

/-- Incoming singleton residual. -/
def incoming (γ : ℕ) (h : Cell) (w : Fin 4 → U) (S : σ) : U :=
  one (fun i => (clip γ).deval h.scene h.u (w i)) S

structure Sound {d : ℕ} [Zoom] (γ : Hy ℕ) (P : Hy ℝ)
    (base h : Hy Cell) (w : Hy (Fin 4 → U))
    (z : Hy (Fin d → U)) (v : Hy (σ → U)) (c : Hy (σ → V d)) : Prop where
  fast (S : σ) : Fast P (v S)
  safe (S : σ) : Ev (∀ t, h.shop.Safe t ((v S - one w S) t))
  stability {S : σ} {candidate : Hy U}
      (hS : S.Nonempty)
      (hfast : Fast P candidate)
      (hsafe : Ev (∀ t, h.shop.Safe t ((candidate - one w S) t)))
      (hweak : ∀ ℓ : Hy U, Mild P ℓ →
        brickPair 0 P (candidate - one w S) ℓ ≺₀[poly] 1)
      (herr : Tiny P ((clip γ).deval h.scene h.u candidate +
        src (clip γ) h.scene h.u v S - incoming γ base w S)) :
      Tiny P (v S - candidate) ∧ ‖c S‖ ≺₀[poly] 1
  test {S : σ} (hS : 2 ≤ S.card) :
    Ev (∀ i, c S i = brickPair 0 P (src (clip γ) h.scene h.u v S) (z i))
  negligible {S : σ} (hS : 2 ≤ S.card) (hc : ‖c S‖ ≺₀[poly] 1) :
    Tiny P ((clip γ).deval h.scene h.u (v S) + src (clip γ) h.scene h.u v S)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots
