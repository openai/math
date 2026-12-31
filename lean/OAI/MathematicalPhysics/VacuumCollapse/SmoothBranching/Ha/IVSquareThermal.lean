module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.IVDualShiny
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVSquareHub
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabWorkshopBoxAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Regularity adapters for shiny machines

High regularity of coefficients (`Shiny`) is convenient under duality.
Here we give the wave-regularity consequences: Label-style conditions
to run and take spectra of evolution, and bootstrapping the solutions
in time. We include box estimates and nearby estimates, as throughout
over fixed-period neighborhoods, with no long-slab uniformity.
Also: a high hub gives the shiny regularity and its nearby and box
versions.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
section
namespace Machine
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Ha Stabilization.Branching.Ha.Machine

open SmoothBranching.Ha.Reactor Stabilization.Branching.Ha.Reactor
open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

abbrev Hot (k : ℕ) := 200010 ≤ k

section Results

variable {I : Type} [Fintype I]
local notation "W" => Ground (I → ℝ)

structure NearbyBoot (k : ℕ) (v : Hy (Machine I)) (c : Shop) (T : Hy (Set ℝ)) : Prop where
  tri {s : ℝ} {j : ℕ} (lo : j + 20 ≤ s) (hi : s ≤ k)
      {f u : Hy W} {A : Hy ℝ} (hu : Ev (v.Sol c 20 T f u))
      (hw : u ≲g[Wave s T] A) (hf : f ≲g[Tri (s-2) j T] A) :
    u ≲g[Tri s (j+2) T] A
  iso {j : ℕ} (hi : j + 20 ≤ k)
      {f u : Hy W} {A : Hy ℝ} (hu : Ev (v.Sol c 20 T f u))
      (hw : u ≲g[Wave (j+20) T] A)
      (hp : Ev (f.Per T)) (hf : f ≲g[Iso (j+20) T] A) :
    u ≲g[Iso j T] A

structure BoxBoot (k : ℕ) (B : Hy Box) (v : HC (Machine I)) (c : Shop)
    (T : Hy (Set ℝ)) : Prop where
  tri {s : ℝ} {j : ℕ} (lo : j + 20 ≤ s) (hi : s ≤ k)
      {f u : HC W} {A : Hy ℝ} (hu : Ev (B.At (v.Sol c 20 T f u)))
      (hw : u ≲g[(Wave s T).box B] A) (hf : f ≲g[(Tri (s-2) j T).box B] A) :
    u ≲g[(Tri s (j+2) T).box B] A
  iso {j : ℕ} (hi : j + 20 ≤ k)
      {f u : HC W} {A : Hy ℝ} (hu : Ev (B.At (v.Sol c 20 T f u)))
      (hw : u ≲g[(Wave (j+20) T).box B] A)
      (hp : Ev (B.At (f.Per T))) (hf : f ≲g[(Iso (j+20) T).box B] A) :
    u ≲g[(Iso j T).box B] A

end Results

class ThermalAPI : Prop where
  established {I : Type} [Fintype I] {m : Machine I} {P k}
      (h : m.Shiny P k) (hk : Hot k)
      {r : ℝ} (lo : threshold ≤ r) (hi : r+1 ≤ k) :
    m.Established P r
  similar {I : Type} [Fintype I] {m : Machine I} {P k} {v : Hy (Machine I)}
      (h : m.ShinyNear P k v) (hk : Hot k)
      {r : ℝ} (hi : r+1 ≤ k) :
    m.Similar r v
  sync {I : Type} [Fintype I] {m : Machine I} {P k} {B : Hy Box} {v : HC (Machine I)}
      (h : m.ShinyBox P k B v) (hk : Hot k)
      {r : ℝ} (hi : r+1 ≤ k) (c : Shop) (T : Hy (Set ℝ)) :
    SyncActual .base B v c r T

  iso {I : Type} [Fintype I] {m : Machine I} {P k} (h : m.Shiny P k) (hk : Hot k)
      {c T} (hc : m.Fit c) (ht : Span T) (hw : m.Window T) {j : ℕ} (hi : j+20 ≤ k)
      {f u} (hu : m.Sol c (j+20 : ℝ) T f u)
      (hp : f.Per T) (hf : (Iso (j+20) T).mem f) :
    (Iso j T).mem u
  near_boot {I : Type} [Fintype I] {m : Machine I} {P k} {v : Hy (Machine I)}
      (h : m.ShinyNear P k v) (hk : Hot k)
      {c : Shop} {T : Hy (Set ℝ)} (hc : Ev (v.Fit c)) (ht : Ev (Span T)) (hw : Ev (v.Window T)) :
    NearbyBoot k v c T
  box_boot {I : Type} [Fintype I] {m : Machine I} {P k} {B : Hy Box} {v : HC (Machine I)}
      (h : m.ShinyBox P k B v) (hk : Hot k)
      {c : Shop} {T : Hy (Set ℝ)}
      (hc : Ev (B.At (v.Fit c))) (ht : Ev (Span T)) (hw : Ev (B.At (v.Window T)))
      {n : ℕ} (hn : Ev (B.dim ≤ n)) :
    BoxBoot k B v c T

  shiny {γ P h k} (w : Hub γ P h k) (hk : HubLevel k) :
    (machine γ h).Shiny P (k-14)
  shiny_near {γ P h k} {v : Hy Cell} (hv : HubNear γ P h k v) :
    (machine γ h).ShinyNear P (k-14) (machine γ v)
  shiny_box {γ P h k} {B : Hy Box} {v : HC Cell} (hv : HubBox γ P h k B v) :
    (machine γ h).ShinyBox P (k-14) B (machine γ v)

namespace Shiny

export ThermalAPI (established iso)
end Shiny
namespace ShinyNear

export ThermalAPI (similar near_boot)
end ShinyNear
namespace ShinyBox

export ThermalAPI (sync box_boot)
end ShinyBox

end Machine
end

namespace Reactor
open Stabilization.Branching Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor
namespace Hub
open Stabilization.Branching.Ha.Reactor.Hub
export Machine.ThermalAPI (shiny)
end Hub
namespace HubNear

export Machine.ThermalAPI (shiny_near)
end HubNear
namespace HubBox

export Machine.ThermalAPI (shiny_box)
end HubBox
end Reactor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
