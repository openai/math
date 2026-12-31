module

public import OAI.CategoryTheory.Langlands.Fishing.Edge
import OAI.NumberTheory.Langlands.TensorPP.Spectate
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Covariance
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Fishing

open NumberTheory.Langlands

open scoped Ac

open WireSys Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

open Meter MeasureTheory Set

variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  {e : S.Label (X ⊗ₒ X) G} (h : S.IsCocycle X e)

variable {U V W : Set G}

include h in
theorem trap (hU : MeasurableSet U) (hV : MeasurableSet V) (hW : MeasurableSet W)
    (he : ∀ g ∈ V, ∀ x ∈ U, g⁻¹ * x ∈ W) :
    (e.cyl13 X).cell U ≤ (e.cyl12 X).cell Vᶜ ⊔ (e.lcyl X).cell W := by
  have ht := triangle h
  rw [(ht.read ht.joint.left ht.joint.right).cell_eq hU,
    ht.joint.left.cell_eq hV.compl, ht.joint.right.cell_eq hW,
    ← cell_union _ (measurable_fst hV.compl) (measurable_snd hW)]
  apply cell_mono _ (measurable_mul hU) ((measurable_fst hV.compl).union (measurable_snd hW))
  rintro ⟨g, x⟩ hp
  by_cases hg : g ∈ V
  · right
    change x ∈ W
    simpa only [inv_mul_cancel_left] using he g hg (g*x) hp
  · exact Or.inl hg

variable [S.Attained]

theorem trap_lamp (hU : MeasurableSet U) (hV : MeasurableSet V) (hW : MeasurableSet W)
    (he : ∀ g ∈ V, ∀ x ∈ U, g⁻¹ * x ∈ W) :
    S.ten.cyl X (lamp h hU).p ≤ e.cell Vᶜ ⊔ S.ten.lcyl X (lamp h hW).p := by
  apply (lamp h hU).upper ⟨X, h.pos, e.cell Vᶜ ⊔ S.ten.lcyl X (lamp h hW).p⟩
  rw [D_le_right]
  apply (trap h hU hV hW he).trans
  apply sup_le
  · exact (S.cyl12_le_cyl12_iff h.pos ..).mpr le_sup_left
  · refine le_trans ?_ ((S.cyl12_le_cyl12_iff h.pos ..).mpr le_sup_right)
    rw [← S.ten.lcyl_cyl_eq]
    exact (S.lcyl_le_lcyl_iff h.pos ..).mpr (lamp h hW).le

end OAI.CategoryTheory.Langlands.Fishing
