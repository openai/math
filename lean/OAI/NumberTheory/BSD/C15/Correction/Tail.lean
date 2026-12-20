module

public import OAI.NumberTheory.BSD.C15.Correction.Positive
public import OAI.NumberTheory.BSD.C13.Frame.Defs
import OAI.NumberTheory.BSD.C13.Frame.Positive
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# PSD comparisons on a tail
-/

public section
namespace OAI.NumberTheory.BSD.Split.inTail

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage BSD.AG
open scoped ComplexOrder

variable {J : Scope} {S : Split J} {T U V : Width}

open Filter Topology in
theorem exists_pred (hu : S.inTail T U) :
    ∃ W, S.inTail T W ∧ (U-W).PD J := by
  have h : ∀ᶠ t : ℚ in 𝓝[>] (0:ℚ), S.inTail T (U - t • projW J) :=
    (hu.open_sub (.proj S.allDiv)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hu, ht : 0 < t⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨_, hu, ?_⟩
  rw [sub_sub_cancel, ← Rat.cast_smul_eq_qsmul ℝ]
  exact FMat.PD.proj.smul (Rat.cast_pos.mpr ht)

variable [LexPSD]

theorem witness (hu : S.inTail T U) (E : Geo) (hv : GoodWidthIn J V) (hle : U ≤ V) :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → MarkVal),
      (∀ i, s i ∈ marks E (V - U)) ∧
      ∀ (C : Stage) (F : LexMod (widthChart E J) C),
        JointMono (fun i => F.act U V (s i)) ∧
        ((∀ W, S.inTail T W → F.Good W) → JointEpi (fun i => F.act U V (s i))) := by
  obtain ⟨_, hw, hw'⟩ := hu.exists_pred
  obtain ⟨ι, hf, hn, s, hs, H⟩ := LexPSD.witness E S.allDiv hw.good hu.good hv hw' hle
  exact ⟨ι, hf, hn, s, hs, fun C F => ⟨(H C F).1, fun h => (H C F).2 (h _ hw)⟩⟩

end OAI.NumberTheory.BSD.Split.inTail
