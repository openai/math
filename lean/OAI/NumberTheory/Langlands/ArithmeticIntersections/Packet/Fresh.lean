module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Local.Locality
import Mathlib.Analysis.Real.Cardinality

/-! There are fresh wires in abundance. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Cardinal

theorem mk_copy : #Copy = 2 ^ 𝔠 := by rw [Copy, mk_set, mk_real]

theorem continuum_lt_copy : 𝔠 < #Copy := by rw [mk_copy]; exact cantor _

theorem copy_infinite : Infinite Copy :=
  Cardinal.infinite_iff.mpr (aleph0_le_continuum.trans continuum_lt_copy.le)

/--
Assignment of distinct fresh wires with prescribed tags.
We can even index by Copy itself.
-/
theorem Local.exists_fresh {s : Set Wire} (hs : Local s) {I : Type} (hi : #I ≤ #Copy)
    (tag : I → Tag) :
    ∃ w : I → Wire, Function.Injective w ∧ (∀ i, (w i).tag = tag i) ∧ (∀ i, w i ∉ s) := by
  let u := Wire.copy '' s
  have hu : #u < #Copy :=
    (mk_image_le.trans hs).trans_lt continuum_lt_copy
  have := copy_infinite
  have h : #I ≤ #(↥(uᶜ)) := by rw [mk_compl_of_infinite u hu]; exact hi
  obtain ⟨f⟩ := h
  exact ⟨fun i => ⟨tag i, f i⟩,
    fun _ _ e => f.injective (Subtype.ext (congrArg Wire.copy e)), fun _ => rfl,
    fun i h => (f i).property ⟨_, h, rfl⟩⟩

theorem Local.exists_notMem {s : Set Wire} (hs : Local s) (tag : Tag) :
    ∃ w : Wire, w.tag = tag ∧ w ∉ s := by
  obtain ⟨w, _, h, h'⟩ := hs.exists_fresh le_rfl (fun _ => tag)
  exact ⟨w ∅, h ∅, h' ∅⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
