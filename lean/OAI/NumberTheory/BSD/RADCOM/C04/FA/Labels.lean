module

public import OAI.NumberTheory.BSD.RADCOM.C04.First.Fields
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.GoodSet

/-!
# Labels through the packet-field tower
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open Filter
variable (E : Curve)

/-- Group of point labels, the union of the tower groups. -/
def labels : AddSubgroup (E.Point KB) where
  carrier := {P | ∃ k, P ∈ E.rational (E.packetField k)}
  zero_mem' := ⟨0, (E.rational _).zero_mem⟩
  add_mem' := by
    rintro P Q ⟨k, h⟩ ⟨l, g⟩
    exact ⟨max k l, (E.rational _).add_mem
      (E.rational_packetField_mono (le_max_left ..) h)
      (E.rational_packetField_mono (le_max_right ..) g)⟩
  neg_mem' := by
    rintro P ⟨k, h⟩
    exact ⟨k, (E.rational _).neg_mem h⟩

theorem mem_labels {P} : P ∈ E.labels ↔ ∃ k, P ∈ E.rational (E.packetField k) := .rfl

theorem packetField_labels (k) : E.rational (E.packetField k) ≤ E.labels :=
  fun _ h => ⟨k, h⟩

theorem eventually_label {P} (h : P ∈ E.labels) :
    ∀ᶠ k in atTop, P ∈ E.rational (E.packetField k) := by
  obtain ⟨k, h⟩ := h
  exact eventually_atTop.2 ⟨k, fun _ h' => E.rational_packetField_mono h' h⟩

theorem seed_labels : E.seed ∈ E.labels := ⟨1, E.seed_packetField Nat.one_pos⟩

theorem dyadic_labels : E.dyadic ≤ E.labels := by
  rintro P ⟨k, h⟩
  exact ⟨k, E.grid_le_packetField k h⟩

theorem gal_rational_normal {F : NF} [Normal ℚ F] (g : Gal(KB/ℚ)) {P}
    (h : P ∈ E.rational F) : E.gal g P ∈ E.rational F := by
  rw [E.mem_rational] at h ⊢
  rw [E.x_gal, E.y_gal]
  have aux : ∀ x ∈ F, g x ∈ F := by
    intro x hx
    let y : F := ⟨x, hx⟩
    change g (algebraMap _ _ y) ∈ F
    rw [← g.restrictNormal_commutes]
    exact (g.restrictNormal _ y).property
  exact ⟨aux _ h.1, aux _ h.2⟩

theorem gal_labels (g : Gal(KB/ℚ)) {P} (h : P ∈ E.labels) :
    E.gal g P ∈ E.labels := by
  obtain ⟨k, h⟩ := h
  exact ⟨k, E.gal_rational_normal g h⟩

instance : Infinite E.labels := by
  exact Infinite.of_injective _ (AddSubgroup.inclusion_injective E.dyadic_labels)

variable [PacketFields]

def pGoodSet : GoodSet := ⟨{p | E.PGood p}, E.eventually_pgood⟩

theorem mem_pGoodSet {p} : p ∈ E.pGoodSet ↔ E.PGood p := .rfl

end OAI.NumberTheory.BSD.RADCOM.Curve
