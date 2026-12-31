module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVSquareTube
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Reactor
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Hubs without an outer boundary

Definitions for the spatially-supported return in the expanding chamber.
A reactor cell is a shop (domain and sub-domain), a base field and a setup
scene. `Firm` packages the conditions we use: a reactor hub, fixed support
condition without outer boundary, and no clipping on the entire torus.
`Strong` adds robust spacelike geometry at the inner boundary, to let us
vary the base field freely. `edit` varies the field and the local settings
but not the delays' setup.

Also `HubNear` and `HubBox` for quantitative regularity of parameter
dependence, with fixed chamber but possibly varying setup.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Ha

open Set SmoothBranching.EAlg Stabilization.Branching.EAlg Ultra SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- The shop imposes only a homogeneous support condition (there is
no outer boundary) and this condition is independent of time. -/
structure Shop.Torus (c : Shop) : Prop where
  out : c.out = univ
  inner (t : ℝ) : c.inner t = c.inner 0

namespace Reactor
open Stabilization.Branching.Ha.Reactor

local notation "U" => Ground (Ten ℝ)
local notation "Conf" => Ground PDE.Ein.Settings

abbrev HubLevel (k : ℕ) := 500100 ≤ k

structure Firm (γ : ℕ) (P : ℝ) (h : Cell) (k : ℕ) : Prop where
  level : HubLevel k
  hub : Hub γ P h k
  torus : h.shop.Torus
  ready : Ready γ univ h.u

structure Strong (γ : ℕ) (P : ℝ) (h : Cell) (k : ℕ) : Prop extends Firm γ P h k where
  robust :
    ∃ ε > 0, ∀ v : U, v.Per univ → (∀ t y, ‖v t y - h.u t y‖ < ε) →
      Shop.Past (optic γ v) univ h.shop.inner

def Cell.edit (h : Cell) (q : U × Conf) : Cell :=
  { h with
    u := q.1
    scene := { h.scene with setup := { h.scene.setup with localS := q.2 } } }

def Cell.dial (h : Cell) : U × Conf := (h.u, h.scene.setup.localS)

abbrev dialGauge (P : ℝ) (k : ℕ) : Gauge (U × Conf) :=
  .prod (Cyclic P k) (Cyclic P k)

structure HubNear (γ : ℕ) (P : ℝ) (h : Cell) (k : ℕ) (x : Hy Cell) : Prop where
  level : HubLevel k
  hub : Hub γ P h k
  lit : Lit γ P h k x
  shop : Ev (x.shop = h.shop)
  period : Ev (Period P x)

set_option synthInstance.maxSize 512 in
structure HubBox (γ : ℕ) (P : ℝ) (h : Cell) (k : ℕ) (B : Hy Box) (x : HC Cell) : Prop where
  dim : ∃ n : ℕ, Ev (B.dim ≤ n)
  vertex (a : Hy (Finset ℕ)) : Ev (a ⊆ B.axes) → HubNear γ P h k (vertex a x)
  iso : x.u ≲g[(Iso k univ).box B] 1
  sheet : x.scene.sheet ≲g[(Score k).box B] 1

variable {γ k : ℕ} {P : ℝ} {h : Cell}

theorem dial_valid : (dialGauge P k).Valid :=
  cyclic_valid.prod cyclic_valid

theorem Hub.dial_mem (w : Hub γ P h k) :
    (dialGauge P k).mem h.dial := by
  have p := w.shape.smooth.setup.localS
  have t := w.period.scene.setup.localS
  obtain ⟨a, ha⟩ := cyclic_mem.mpr ⟨w.per, w.period.u, w.iso⟩
  obtain ⟨b, hb⟩ := cyclic_mem.mpr ⟨fun t _ => p.per t, t, p.iso t (zero_lt_one.trans_le w.one)⟩
  exact ⟨max a b, cyclic_valid.mono ha (le_max_left ..), cyclic_valid.mono hb (le_max_right ..)⟩

theorem Hub.lower (w : Hub γ P h k) {j} (lo : j ≤ k) : Hub γ P h j :=
  { w with shape := w.shape.of_le (by exact_mod_cast lo)
           iso := w.iso.imp fun _ hu => Iso_of_le hu lo }

theorem Firm.of_le (w : Firm γ P h k) {j} (lo : HubLevel j) (hi : j ≤ k) :
    Firm γ P h j :=
  {w with hub := w.hub.lower hi, level := lo}

end Reactor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
