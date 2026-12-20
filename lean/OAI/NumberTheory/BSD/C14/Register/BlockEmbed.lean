module

public import OAI.NumberTheory.ShaFiniteness.Direct.Mix

import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
# Transport direct decompositions along lattice embeddings

Embedding scales lengths. The corresponding blocks in the target are
given by `Embed.blocks`.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness.Embed

variable {L M : Type*} [RankLat L] [RankLat M] {f : L → M} {c : ℝ}
  (e : Embed c f)

/-! ## Suprema and infima -/

include e

theorem map_iSup {ι : Sort*} (x : ι → L) :
    f (⨆ i, x i) = ⨆ i, f (x i) :=
  BSD.map_iSup_of_continuous e.toPush.continuous e.toGrade.bot e.sup x

theorem map_iInf {ι : Sort*} (x : ι → L) :
    f (⨅ i, x i) = ⨅ i, f (x i) :=
  BSD.map_iInf_of_continuous e.toPush.continuous e.top e.inf x

/-! ## Blocks -/

variable {ι : Type*} [Fintype ι]

/-- Push forward a direct decomposition. -/
def blocks (e : Embed c f) (b : Blocks L ι) : Blocks M ι where
  block i := f (b.block i)
  cover := by rw [← e.map_iSup, b.cover, e.top]
  mass := by simp only [e.len_eq, ← Finset.mul_sum, b.mass, ← e.toGrade.total_eq]

variable (b : Blocks L ι)

@[simp] theorem block_blocks (i) : (e.blocks b).block i = f (b.block i) := rfl

theorem blocks_eq_iff {b' : Blocks M ι} :
    e.blocks b = b' ↔ ∀ i, f (b.block i) = b'.block i := by
  rw [Blocks.ext_iff, funext_iff]
  rfl

theorem blocks_injective (hc : 0 < c) :
    Function.Injective (e.blocks (ι := ι)) := by
  intro b b' he
  rw [e.blocks_eq_iff] at he
  exact Blocks.ext (funext fun i => e.injective hc (he i))

theorem exists_blocks (hc : 0 < c) {b' : Blocks M ι}
    (h : ∀ i, b'.block i ∈ Set.range f) : ∃ b, e.blocks b = b' := by
  choose block hb using h
  have cover : ⨆ i, block i = ⊤ := by
    apply e.injective hc
    simp only [e.map_iSup, hb, b'.cover, e.top]
  have mass : ∑ i, len (block i) = total L := by
    apply mul_left_cancel₀ hc.ne'
    simp only [Finset.mul_sum, ← e.len_eq, hb, b'.mass, ← e.toGrade.total_eq]
  exact ⟨⟨block, cover, mass⟩, (e.blocks_eq_iff _).mpr hb⟩

theorem map_glue (x : ι → L) : f (b.glue x) = (e.blocks b).glue (fun i => f (x i)) := by
  simp only [Blocks.glue, e.map_iSup, e.inf, block_blocks]

theorem map_mask (s : Set ι) : f (b.mask s) = (e.blocks b).mask s := by
  simp only [Blocks.mask, e.map_iSup, block_blocks]

theorem map_grade [LinearOrder ι] (x : L) : f (b.grade x) = (e.blocks b).grade (f x) := by
  simp only [Blocks.grade, e.map_glue, e.sup, e.map_mask]

theorem split_map {x} (hx : b.Split x) : (e.blocks b).Split (f x) := by
  unfold Blocks.Split; rw [← e.map_glue b (fun _ => x), hx]

theorem split_map_iff (hc : 0 < c) {x} : (e.blocks b).Split (f x) ↔ b.Split x := by
  rw [Blocks.Split, Blocks.Split, ← e.map_glue b (fun _ => x), (e.injective hc).eq_iff]

theorem blocks_coarsen {κ : Type*} [Fintype κ] (p : ι → κ) :
    e.blocks (b.coarsen p) = (e.blocks b).coarsen p :=
  Blocks.ext (funext fun j => e.map_mask b {i | p i = j})

theorem blocks_joint {κ : Type*} [Fintype κ] (d : Blocks L κ)
    (h : ∀ j, b.Split (d.block j)) :
    e.blocks (b.joint d h) = (e.blocks b).joint (e.blocks d) (fun j => e.split_map b (h j)) :=
  Blocks.ext (funext fun _ => e.inf ..)

/-! ## Mixing -/

variable [FTh L] [FTh M]

private theorem cut_pushF (x : F L) (t : ℝ) : cut (pushF f x) t = f (cut x t) :=
  e.toPush.cut_push x t

theorem pushF_mix (x : ι → F L) :
    pushF f (b.mix x) = (e.blocks b).mix (fun i => pushF f (x i)) := by
  apply cut_ext
  intro t
  simp only [cut_pushF e, Blocks.cut_mix, e.map_glue]

theorem fits_pushF {x} (hx : b.Fits x) : (e.blocks b).Fits (pushF f x) := by
  intro t
  rw [cut_pushF e]
  exact e.split_map b (hx t)

theorem fits_pushF_iff (hc : 0 < c) {x} : (e.blocks b).Fits (pushF f x) ↔ b.Fits x := by
  unfold Blocks.Fits
  simp only [cut_pushF e]
  exact forall_congr' fun _ => e.split_map_iff b hc

theorem pushF_flag (s : ι → ℝ) :
    pushF f (b.flag s) = (e.blocks b).flag s := by
  apply cut_ext
  intro t
  rw [cut_pushF e, Blocks.cut_flag, Blocks.cut_flag, e.map_mask]

theorem pushF_blocks_add (x : F L) (s : ι → ℝ) :
    pushF f (b.add x s) = (e.blocks b).add (pushF f x) s := by
  apply cut_ext
  intro t
  simp only [cut_pushF e, Blocks.cut_add, e.map_glue]

omit e [RankLat M] [FTh M] in
/-- Like `Blocks.cut_grF`, but also allowing large index. -/
private theorem cut_grF [LinearOrder ι] (x : F L) (t : ℝ) :
    cut (b.grF x) t = b.grade (cut x t) := by
  have h : Grade 1 b.grade :=
    ⟨zero_le_one, b.split_top.grade, b.mono_grade, fun _ => by rw [Blocks.len_grade, one_mul]⟩
  exact h.toPush.cut_push x t

theorem pushF_grF [LinearOrder ι] (x : F L) :
    pushF f (b.grF x) = (e.blocks b).grF (pushF f x) := by
  apply cut_ext
  intro t
  rw [cut_pushF e, cut_grF, cut_grF, cut_pushF e, e.map_grade]

end OAI.NumberTheory.ShaFiniteness.Embed
