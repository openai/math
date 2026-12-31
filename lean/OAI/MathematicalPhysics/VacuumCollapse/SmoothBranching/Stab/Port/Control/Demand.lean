module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Device
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow

/-!
# Physical device demand

Connects laser expansion (Hl) to local feedback controller (Hk4). Here we use **physical** proper-time angular
profiles and densities for proper time × plane angle-coordinate Lebesgue.
Each axis has one patch, the `duty`, on which the device actually reads
and can emit. The quartic identity uses the rescaled profile in `Demands`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra
open scoped ContDiff FastInstances Topology

/-- Small positive width not too small for our estimates. -/
structure Narrow (b : Budget) (δ : Hy ℝ) : Prop where
  pos : Ev (0 < δ)
  tiny : δ ≺ 1
  inv : δ⁻¹ ≲[b] 1

def duty (δ r : ℝ) : Set Desk := {x | |x.1| ≤ δ ∧ ‖x.2‖ ≤ r}

/-- Admissible physical offset, only germ matters. -/
def Offset (b : Budget) (y : Hy (Desk → ℝ)) : Prop :=
  ∀ x : Hy Desk, Near (𝓝 0) x → SmoothJetAt b 1 y x

/-- Admissible physical density supported on the duty. -/
structure Emits (b : Budget) (δ r : Hy ℝ) (Z : Hy (Desk → ℝ)) : Prop
    extends Tame b Z where
  support : Ev (Function.support Z ⊆ duty δ r)

namespace Device

/-- Physical demand with strength factor h⁴.
`v` is the smooth reading fed to the device in rescaled variables,
agreeing with the physical reading `y` on the duty. -/
def Demands (L : Device) (h δ r : ℝ) (Z y : Desk → ℝ) : Prop :=
  ∃ v : Desk → ℝ, ContDiff ℝ ∞ v ∧
    (∀ x ∈ duty δ r, v (x.1 / δ, x.2) = y x) ∧
    ∀ x : Desk, δ * Z x = h ^ 4 * L v (x.1 / δ, x.2)

namespace Demands

variable {L : Device} {h δ r : ℝ} {Z y Z' y' : Desk → ℝ}

lemma congr (hy : L.Demands h δ r Z y) (he : Set.EqOn y y' (duty δ r)) :
    L.Demands h δ r Z y' := by
  obtain ⟨v, hv, hyr, hem⟩ := hy
  exact ⟨v, hv, fun x hx => (hyr x hx).trans (he hx), hem⟩

lemma support (hy : L.Demands h δ r Z y) (hL : L.Nice r) (hδ : 0 < δ) :
    Function.support Z ⊆ duty δ r := by
  obtain ⟨v, hv, -, hem⟩ := hy
  intro x hx
  have hz : δ * Z x ≠ 0 := mul_ne_zero hδ.ne' hx
  rw [hem] at hz
  obtain ⟨hs : |x.1 / δ| ≤ _, hw⟩ := hL.support hv (right_ne_zero_of_mul hz)
  rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ, one_mul] at hs
  exact ⟨hs, hw⟩

lemma add (hy : L.Demands h δ r Z y) (hy' : L.Demands h δ r Z' y') (hL : L.Nice r) :
    L.Demands h δ r (Z + Z') (y + y') := by
  obtain ⟨v, hv, hyr, hem⟩ := hy
  obtain ⟨w, hw, hyr', hem'⟩ := hy'
  refine ⟨v + w, hv.add hw, ?_, ?_⟩
  · intro x hx
    rw [Pi.add_apply, Pi.add_apply, hyr x hx, hyr' x hx]
  · intro x
    rw [Pi.add_apply, mul_add, hem, hem', hL.add hv hw, Pi.add_apply, mul_add]

lemma smul (hy : L.Demands h δ r Z y) (c : ℝ) (hL : L.Nice r) :
    L.Demands h δ r (c • Z) (c • y) := by
  obtain ⟨v, hv, hyr, hem⟩ := hy
  refine ⟨c • v, hv.const_smul c, ?_, ?_⟩
  · intro x hx
    rw [Pi.smul_apply, hyr x hx, Pi.smul_apply]
  · intro x
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, hem, mul_left_comm, hL.smul hv,
      Pi.smul_apply, smul_eq_mul]

end Demands
end Device

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control
