module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVRoundtrip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVSquareHub
public import OAI.MathematicalPhysics.VacuumCollapse.IVTaylorAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# A forcing column realizing periodic data

If `u` is a periodic mode, multiply by a clock function `t ↦ χ(t/P)` increasing
by one each period. Vanishing derivative and zero value at zero make the product's
Cauchy data vanish over the initial seam; over the final seam they are exactly
the initial data of `u`. Meanwhile the residual is periodic because the product
returns plus `u`. Thus this column precisely realizes the desired period kick.

This constructor is linear. The contract here asks for the reactor setting to
keep coefficient and regularity bookkeeping simple.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Ha Stabilization.Branching.Ha.Machine

open Set SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

def rise (P t : ℝ) : ℝ :=
  t/P - Real.sin (t/P * (2 * Real.pi)) / (2 * Real.pi)

def ramp (P : ℝ) {I : Type} :
    Ground (I → ℝ) →ₗ[ℝ] Ground (I → ℝ) where
  toFun u t := rise P t • u t
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' a u := funext fun t => smul_comm (rise P t) a (u t)

def column {I : Type} [Fintype I] (l : Machine I) (P : ℝ) :
    Ground (I → ℝ) →ₗ[ℝ] Ground (I → ℝ) :=
  l.op ∘ₗ ramp P

open SmoothBranching.Ha.Reactor Stabilization.Branching.Ha.Reactor Filter
open scoped Topology

class ColumnAPI : Prop where
  pass {γ : ℕ} {P : ℝ} {r : Cell} {k j : ℕ} {u : U} (h : Firm γ P r k)
      (lo : 100 ≤ j) (hi : j + 3 ≤ k) (hu : r.shop.Tube P (j+3) u)
      (he : (machine γ r).op u = 0) :
    r.shop.Tube P j ((machine γ r).column P u) ∧
    (machine γ r).kick r.shop P ((machine γ r).column P u) = u.pair 0
  off {γ : ℕ} {P : ℝ} {r : Cell} {k : ℕ} {u : U} (h : Firm γ P r k)
      (hc : u.Class 2 univ) {t : ℝ} {x : V 3} (ho : Stabilization.Taylor.Off r.scene t x)
      (hz : u.uncurry =ᶠ[𝓝 (tx t x)] 0) :
    (machine γ r).column P u t x = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine
