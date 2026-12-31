module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneMessage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstPack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Coords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# The drawer of slow packet messages

Interface to reserve longitudinal space early on (`Safety`). The drawer
itself is designed here, but its suitability (soundness) is proved
separately, to avoid depending here on the
station verification.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open Function Packet Wedge

@[expose] public section

/-- A set of slow parcels (indexed by keys) and safety reserve. -/
structure Drawer where
  keys : Finset ℕ
  tone : ℕ → ℝ
  width : ℝ
  buffer : ℝ

namespace Drawer

def parcel (D : Drawer) (i : ℕ) : Parcel :=
  .slow (D.tone i) D.width

/-- Region to cover all packet cages; for positive `w`, bounded and away from transverse zero. -/
def region (w : ℝ) : Set (X 3) :=
  {x | ‖x‖ ≤ w ∧ w⁻¹ ≤ ‖X.tail x‖}

abbrev Bin := ℕ → X 3 → Fin 2 → ℂ

variable [Epoch]

def Fits (w : ℝ) (x : X 3) : Prop :=
  ‖x‖ ≤ w ∧ w⁻¹ ≤ ‖X.tail x‖ ∧ |x 0| ≤ w * rho rates (X.tail x)

/-- Exact splitting of a message into slow parcels. -/
structure Split (D : ℋ Drawer) (f : ℋ Source.Profile) (g : ℋ Bin) : Prop where
  eqn : Ev (∀ x j, f x j = ∑ i ∈ D.keys, 2 * (g i x j).re)
  label : Ev (∀ i ∈ D.keys, support (g i) ⊆ (D.parcel i).cage)
  packed (i : ℋ ℕ) (hi : Ev (i ∈ D.keys)) : Packed (D.parcel i) (g i) 1

/-- Uniform splits, and enough space for all cages within the safety reserve. -/
structure Sound (D : ℋ Drawer) : Prop where
  reserve : K.Bd 0 D.buffer ∧ Ev (1 ≤ D.buffer)
  roomy : Ev (Real.log K.val ≤ D.width)
  card : K.Bd 0 (D.keys.card : ℋ ℝ)
  shape (i : ℋ ℕ) (hi : Ev (i ∈ D.keys)) : Shape (D.parcel i)
  fits : Ev (∀ x ∈ region D.width, Fits D.buffer x)
  base : ∃ g : ℋ Bin, Split D station.profile g
  read (k : ℋ ReadKnob) (hk : Ev (‖k‖ ≤ 1)) : ∃ g : ℋ Bin, Split D (readMail k) g
  linear : Ev (IsLinearMap ℝ readMail)

end Drawer
end

-- Fallback outside the good set, for an unconditional safety bound.

public def drawer [Epoch] : ℋ Drawer := by
  classical
  exact @dite (ℋ Drawer) (∃ D : ℋ Drawer, Drawer.Sound D) _
    Exists.choose (fun _ => ⟨∅, 0, 0, 1⟩)

public theorem drawer_ok [Epoch] (h : ∃ D : ℋ Drawer, Drawer.Sound D) :
    Drawer.Sound drawer := by
  unfold drawer
  rw [dite_eq_left h]
  exact h.choose_spec

public theorem drawer_bound [Epoch] : K.Bd 0 drawer.buffer ∧ Ev (1 ≤ drawer.buffer) := by
  by_cases h : ∃ D : ℋ Drawer, Drawer.Sound D
  · exact (drawer_ok h).reserve
  · unfold drawer
    rw [dite_eq_right h]
    exact ⟨K.const_bd (1 : ℝ), Ev.all le_rfl⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
