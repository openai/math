module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.AxisCopies
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.CutLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SoftShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis

/-!
# Rank scaling of key repetition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut

open Classical Finset
section Rank
variable {S : RankPP Mat ℝ} {X Y : Cut S} {K : Finset Key} {s : Set Key}
  (x : X.In s) (y : Y.In s) (d : DirectKeys s K)

include x d

theorem rk_tensor_axis : (X ⊗ᵤ axis K).rk = #K * X.rk := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert k K h ih =>
    have meet := inf_tensor_inf_of x
      (le_axis.mp (axis_mono (singleton_subset_iff.mpr (mem_insert_self k K)))) x
      (le_axis.mp (axis_mono (subset_insert k K))) d
    rw [inf_idem, ← axis_inter,
        show {k} ∩ K = ∅ by ext; simp; aesop, axis_empty, tensor_bot] at meet
    rw [tensor_axis_insert, rk_sup, ← meet, ih (d.mono le_rfl (subset_insert k K)),
      tensor_axis_singleton, rk_rekey, card_insert_of_notMem h]
    simp
    ring

include y

theorem inf_tensor_axis :
    (X ⊓ Y) ⊗ᵤ axis K = X ⊗ᵤ axis K ⊓ Y ⊗ᵤ axis K := by
  simpa using inf_tensor_inf_of x (le_axis.mp le_rfl) y (le_axis.mp le_rfl) d

end Rank

variable {S : Space}

theorem isometry_rekey (φ : Key ↪ Key) : Isometry (rekey (S:=S) φ) :=
  Isometry.of_dist_eq fun X Y => by
    simp [dist_eq_gap, gap_def, ← rekey_inf]

theorem continuous_tensor_axis (K : Finset Key) :
    Continuous (fun X : Cut S => X ⊗ᵤ axis K) := by
  induction K using Finset.induction_on with
  | empty => simp; exact continuous_const
  | @insert k K _ ih =>
    simp only [tensor_axis_insert, tensor_axis_singleton]
    exact (isometry_rekey _).continuous.sup ih

theorem span_tensor_axis {ι : Type*} {f : ι → Cut S} (b : BddAbove (Set.range f)) (K : Finset Key) :
    span f ⊗ᵤ axis K = span (fun i => f i ⊗ᵤ axis K) := by
  have up i := tensor_mono (le_span b i) (le_refl (axis K))
  have bb : BddAbove (Set.range fun i => f i ⊗ᵤ axis K) := ⟨_, Set.forall_mem_range.mpr up⟩
  refine le_antisymm ?_ (span_le up)
  exact span_induction b (P:=fun X => X ⊗ᵤ axis K ≤ _)
    (by simp)
    (fun X Y h k => by rw [sup_tensor_axis]; exact sup_le h k)
    (isClosed_le (continuous_tensor_axis K) continuous_const) (le_span bb)
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut
