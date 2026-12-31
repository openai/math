module

public import OAI.NumberTheory.Langlands.AF.AFDefs
public import OAI.NumberTheory.Langlands.LayoutSplit
public import OAI.NumberTheory.Langlands.AF
public import OAI.NumberTheory.Langlands.SplitFinite
public import OAI.NumberTheory.Langlands.Grading.Grade
public import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.SbDist

/-!
# Transport of layouts by additive functors
-/

@[expose] public section
noncomputable section

/-!
## Mapping layouts by additive functors
-/

namespace OAI.NumberTheory.Langlands.AF

variable {C D : Ac} {X : C} {ι κ : Type*}

def splitMap (F : AF C D) (S : Split X ι) : Split (F X) ι where
  proj s := F.map (S.proj s)
  proj_univ := by simp
  proj_empty := by simp
  proj_seq s t := by rw [← F.map_seq, S.proj_seq]
  proj_add_compl s := by rw [← F.map_add, S.proj_add_compl, F.map_aid]

@[simp] theorem proj_splitMap (F : AF C D) (S : Split X ι) (s : Set ι) :
    (F.splitMap S).proj s = F.map (S.proj s) := rfl

theorem splitMap_map (F : AF C D) (S : Split X ι) (f : ι → κ) :
    F.splitMap (S.map f) = (F.splitMap S).map f := rfl

variable [Abel C] [Abel D]

def layoutMap (F : AF C D) (L : Layout X ι) : Layout (F X) ι where
  obj := F L.obj
  split := F.splitMap L.split
  pack := F.relMap L.pack

theorem layoutMap_map (F : AF C D) (L : Layout X ι) (f : ι → κ) :
    F.layoutMap (L.map f) = (F.layoutMap L).map f := rfl

end OAI.NumberTheory.Langlands.AF

/-!
## Transporting splits
-/

namespace OAI.NumberTheory.Langlands.AF
open scoped Ac
variable {C D E : Ac} [Abel C] [Abel D] [Abel E] {X Y : C} {ι : Type*}

variable (F : AF C D) {S : Split X ι} {T : Split Y ι}

theorem relMap_blockwise {R : RelA X Y} (h : R.Blockwise S T) :
    (F.relMap R).Blockwise (F.splitMap S) (F.splitMap T) :=
  fun s => F.relMap_maps (h s)

theorem map_blockwise {f : Mor X Y} (h : f.Blockwise S T) :
    (F.map f).Blockwise (F.splitMap S) (F.splitMap T) := by
  rw [← Mor.asRel_blockwise, ← relMap_asRel]
  exact F.relMap_blockwise h.asRel

namespace Exact
variable {F} (h : F.Exact)
include h

theorem sub_part (S : Split X ι) (s : Set ι) :
    F.sub (S.part s) = (F.splitMap S).part s :=
  h.sub_range (S.proj s)

theorem sub_block (S : Split X ι) (i : ι) :
    F.sub (S.block i) = (F.splitMap S).block i :=
  h.sub_part S {i}

theorem sub_stable {A : Sb X} (ha : S.Stable A) :
    (F.splitMap S).Stable (F.sub A) := fun s => by
  change F.sub A ≤ (F.map (S.proj s)).pull (F.sub A)
  rw [← h.sub_pull]
  exact F.sub_mono (ha s)

theorem relMap_onSb (R : RelA X Y) (A : Sb X) (B : Sb Y) :
    F.relMap (R.onSb A B) = (F.relMap R).onSb (F.sub A) (F.sub B) := by
  ext x y
  obtain ⟨p, rfl, rfl⟩ := F.exists_relMap_pair x y
  change _ ↔ F.relMap R _ _ ∧ _ ∧ _
  rw [relMap_pair, relMap_pair, RelA.sb_onSb, Sb.prod, h.sub_inf, h.sub_inf, h.sub_pull, h.sub_pull]
  rfl

variable [Finite ι]

theorem sub_mix (S : Split X ι) (A : ι → Sb X) :
    F.sub (S.mix A) = (F.splitMap S).mix (fun i => F.sub (A i)) := by
  apply (h.sub_stable (S.stable_mix A)).eq_of_block (Split.stable_mix _ _)
  intro i
  rw [Split.mix_inf_block, ← h.sub_block, ← h.sub_inf, S.mix_inf_block, h.sub_inf]

theorem relMap_mix (S : Split X ι) (T : Split Y ι) (r : ι → RelA X Y) :
    F.relMap (.mix S T r) = .mix (F.splitMap S) (F.splitMap T) (fun i => F.relMap (r i)) := by
  apply (F.relMap_blockwise (RelA.mix_blockwise S T r)).ext_block (RelA.mix_blockwise _ _ _)
  intro i
  rw [RelA.mix_block, ← h.sub_block, ← h.sub_block, ← h.relMap_onSb, RelA.mix_block, h.relMap_onSb]

theorem relMap_core (S : Split X ι) (T : Split Y ι) (R : RelA X Y) :
    F.relMap (R.core S T) = (F.relMap R).core (F.splitMap S) (F.splitMap T) :=
  h.relMap_mix S T _

end Exact

omit [Abel C] [Abel D] [Abel E] in
theorem seq_splitMap (G : AF D E) (S : Split X ι) :
    (F.seq G).splitMap S = G.splitMap (F.splitMap S) := rfl

omit [Abel C] in
@[simp] theorem id_splitMap (S : Split X ι) : (AF.id C).splitMap S = S := rfl

theorem layoutMap_split (S : Split X ι) :
    F.layoutMap S.layout = (F.splitMap S).layout := by simp [layoutMap, Split.layout]

@[simp] theorem id_layoutMap (L : Layout X ι) :
    (AF.id C).layoutMap L = L := by simp [layoutMap]

variable {F}

theorem Exact.seq_layoutMap (h : F.Exact) (G : AF D E) (L : Layout X ι) :
    (F.seq G).layoutMap L = G.layoutMap (F.layoutMap L) := by
  unfold layoutMap
  rw [h.seq_relMap]
  rfl

theorem Exact.layoutMap_post (h : F.Exact) (L : Layout X ι) (R : RelA X Y) :
    F.layoutMap (L.post R) = (F.layoutMap L).post (F.relMap R) := by
  simp only [layoutMap, Layout.post, h.relMap_seq]

end OAI.NumberTheory.Langlands.AF

/-!
## Mapping gradings by exact functors
-/

namespace OAI.NumberTheory.Langlands.AF.Exact
open scoped Ac

variable {C D : Ac} [Abel C] [Abel D] {F : AF C D} {X Y Z W : C} {ι κ : Type*}
variable [LinearOrder ι] [Fintype ι]

variable (h : F.Exact)

private theorem subSup {F : AF C D} (h : F.Exact) (s : Finset κ) (a : κ → Sb X) :
    F.sub (s.sup a) = s.sup (fun i => F.sub (a i)) := by
  classical
  induction s using Finset.induction_on <;> simp [*, h.sub_sup]

def gradingMap (h : F.Exact) (G : Grading X Y ι) : Grading (F X) (F Y) ι where
  split := F.splitMap G.split
  cut i := F.relMap (G.cut i)
  range i := by rw [← h.sub_rel_range, G.range, h.sub_block]
  mulVal i := by rw [← h.sub_rel_mulVal, G.mulVal, F.sub_bot]
  ker i := by rw [← h.sub_rel_ker, G.ker, subSup h]; simp only [h.sub_rel_dom]
  total := by
    rw [← F.sub_top, ← G.total, subSup h]
    simp only [h.sub_rel_dom]

@[simp] theorem gradingMap_split (G : Grading X Y ι) :
    (h.gradingMap G).split = F.splitMap G.split := rfl

@[simp] theorem gradingMap_cut (G : Grading X Y ι) (i : ι) :
    (h.gradingMap G).cut i = F.relMap (G.cut i) := rfl

theorem gradingMap_blockwise {G : Grading X Y ι} {S : Split X κ} {T : Split Y κ}
    (hg : G.Blockwise S T) : (h.gradingMap G).Blockwise (F.splitMap S) (F.splitMap T) :=
  fun i => F.relMap_blockwise (hg i)

theorem sub_grSub (G : Grading X Y ι) (A : Sb X) :
    F.sub (G.grSub A) = (h.gradingMap G).grSub (F.sub A) := by
  simp only [Grading.grSub, subSup h, h.sub_rel_push, gradingMap_cut]

private theorem pushSup (f : Mor X Y) (s : Finset κ) (a : κ → Sb X) :
    f.push (s.sup a) = s.sup (fun i => f.push (a i)) := by
  classical
  induction s using Finset.induction_on <;> simp [*, Mor.push_sup]

theorem relMap_grRel (G : Grading X Y ι) (H : Grading Z W ι) (R : RelA X Z) :
    F.relMap (G.grRel H R) =
      (h.gradingMap G).grRel (h.gradingMap H) (F.relMap R) := by
  apply RelA.sb_inj.mp
  rw [sb_relMap, Grading.grRel, RelA.sb_ofSb, subSup h, pushSup, Grading.grRel, RelA.sb_ofSb]
  simp only [← sb_relMap, h.relMap_seq, relMap_flip, gradingMap_cut]

end OAI.NumberTheory.Langlands.AF.Exact

/-!
## Scaling layout defects
-/

namespace OAI.NumberTheory.Langlands.AF.Scales
open scoped Ac

variable {C D : Ac} [Abel C] [Abel D] [Measured C] [Measured D] {F : AF C D} {X Y : C}
  {ι κ : Type*} {r ε : ℝ}

theorem rank_mul (h : F.Scales r) (R : RelA X Y) :
    (F.relMap R).rank (len D) = r * R.rank (len C) := by
  simp only [RelA.rank, ← h.exact.sub_rel_range, ← h.exact.sub_rel_mulVal, h.sb_mul, mul_sub]

theorem defect_mul (h : F.Scales r) (R : RelA X Y) :
    (F.relMap R).defect (len D) = r * R.defect (len C) := by
  simp only [RelA.defect, h.len_mul, h.rank_mul, mul_sub, mul_add]
  rw [mul_left_comm]

theorem layout_defect_mul (h : F.Scales r) (L : Layout X ι) :
    (F.layoutMap L).defect (len D) = r * L.defect (len C) :=
  h.defect_mul _

theorem dist₁_mul (h : F.Scales r) (R S : RelA X Y) :
    (F.relMap R).dist₁ (len D) (F.relMap S) = r * R.dist₁ (len C) S := by
  rw [RelA.dist₁, RelA.dist₁, sb_relMap, sb_relMap, ← h.sbDist_mul]
  refine le_antisymm ((len D).sbDist_push ..) ?_
  apply le_trans _ ((len D).sbDist_push (F.bipIso X Y).inv _ _)
  simp [← Mor.seq_push]

theorem aligns (h : F.Scales r) {L M : Layout X ι} (ha : L.Aligns (len C) M ε) :
    (F.layoutMap L).Aligns (len D) (F.layoutMap M) (r * ε) := by
  obtain ⟨R, hb, hd, h₁, h₂⟩ := ha
  unfold layoutMap
  refine ⟨F.relMap R, F.relMap_blockwise hb,
    le_of_eq_of_le (h.defect_mul R) (mul_le_mul_of_nonneg_left hd h.nonneg), ?_, ?_⟩
  · dsimp
    rw [← h.exact.relMap_seq, h.dist₁_mul]
    exact mul_le_mul_of_nonneg_left h₁ h.nonneg
  · dsimp
    rw [← relMap_flip, ← h.exact.relMap_seq, h.dist₁_mul]
    exact mul_le_mul_of_nonneg_left h₂ h.nonneg

theorem refines (h : F.Scales r) {L : Layout X ι} {M : Layout X κ} {f : ι → κ}
    (ha : L.Refines (len C) M f ε) :
    (F.layoutMap L).Refines (len D) (F.layoutMap M) f (r * ε) :=
  h.aligns ha

theorem copies (h : F.Scales r) [Fintype κ] [LinearOrder κ] {G : Grading X Y κ}
    {L : Layout X ι} {M : Layout Y ι} (hc : G.Copies (len C) L M ε) :
    (h.exact.gradingMap G).Copies (len D) (F.layoutMap L) (F.layoutMap M) (r * ε) := by
  obtain ⟨_, _, S, T, H, R, hb, hd, h₁, h₂⟩ := hc
  refine ⟨_, _, _, _, h.exact.gradingMap H, F.relMap R,
    h.exact.gradingMap_blockwise hb, ?_, h.aligns h₁, ?_⟩
  · rw [← h.exact.relMap_grRel, h.defect_mul]
    exact mul_le_mul_of_nonneg_left hd h.nonneg
  · rw [← h.exact.relMap_grRel]
    exact h.aligns h₂

theorem defect_eq (h : F.Scales 1) (R : RelA X Y) :
    (F.relMap R).defect (len D) = R.defect (len C) := by rw [h.defect_mul, one_mul]

theorem layout_defect_eq (h : F.Scales 1) (L : Layout X ι) :
    (F.layoutMap L).defect (len D) = L.defect (len C) := h.defect_eq _

theorem dist₁_eq (h : F.Scales 1) (R S : RelA X Y) :
    (F.relMap R).dist₁ (len D) (F.relMap S) = R.dist₁ (len C) S := by
  rw [h.dist₁_mul, one_mul]

end OAI.NumberTheory.Langlands.AF.Scales
