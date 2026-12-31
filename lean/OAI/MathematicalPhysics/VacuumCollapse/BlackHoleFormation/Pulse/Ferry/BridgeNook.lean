module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeBasic

/-!
# Spatial end of the Ferry

For the ADM comparison we use a thin cone in P around vx=1.
Here we may simply use advanced coordinates, the metric of the
handoff calculation, and x directed to the future.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open Kerr

open SmoothBranching

def nook (δ : ℝ) : Set (V 4) :=
  {z | x z ∈ Ioo 0 δ ∧ z 0 * x z ∈ Ioo 0.997 1.003}

lemma open_nook (δ) : IsOpen (nook δ) :=
  (isOpen_Ioo.preimage continuous_x).inter
    (isOpen_Ioo.preimage ((continuous_apply 0).mul continuous_x))

lemma eventually_nook {α : Type*} {l : Filter α} {f : α → V 4}
    (hx : Tendsto (x ∘ f) l (𝓝[>] 0))
    (hv : Tendsto (fun a => f a 0 * x (f a)) l (𝓝 1))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ a in l, f a ∈ nook δ :=
  (hx.eventually (Ioo_mem_nhdsGT hδ)).and
    (hv.eventually (Ioo_mem_nhds (by norm_num) (by norm_num)))

structure Room (b : Ferry) : Prop where
  endcone (T : ℝ) : ∃ δ > 0, ∀ z ∈ nook δ, z ∈ b.earlyP ∧ T < z 0 ∧
    b.toF z 0 < -T ∧ 0 < b.lag z ∧ b.hP.causal z (inward z)
  compact {δ : ℝ} : 0 < δ → IsCompact {z ∈ b.earlyP | δ ≤ x z}

def From (b : Ferry) (g : V 4 → Mat 4 4) : Prop :=
  b.Room ∧ ∃ δ > 0, EqOn b.hP.mat g (nook δ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry
