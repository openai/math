module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.SplitInd
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.SignAction
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.WidthLaw
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackWidth

/-!
# Width-displacement identity
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*}

section
variable [Finite ι] (s : C.Stack ι)

variable [C.Length] [C.Complete] (g : C.NoTwo)
include g
variable (x : s.total.Flag) (a : ι → ZMod 2)

theorem width_indicator_sign :
    s.width x (({i | a i = 0} : Set ι).indicator 1) =
      gap x (s.signFlag a x) := by
  let := Fintype.ofFinite ι
  rw [width_eq, ← Blocks.integral_width, ← integral_gap_cut]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Blocks.width_indicator]
  change len (x.atCut t) - (len (x.atCut t ⊓ ↑(s.blocks.mask _)) +
    len (x.atCut t ⊓ ↑(s.blocks.mask _))) = gap (x.atCut t) ((s.signFlag a x).atCut t)
  rw [coe_mask, coe_mask, (s.via_signFlag a).cut, gap_eq,
    s.len_inf_map_diagSign a g (x.atCut_le t)]

omit g in
theorem width_add_const (c : ι → ℝ) (r : ℝ) :
    s.width x (fun i => c i + r) = s.width x c := by
  let := Fintype.ofFinite ι
  rw [width_eq, Blocks.width_add_const, width_eq]

theorem width_sign :
    s.width x (fun i => if a i = 0 then 1 else -1) = d1 x (s.signFlag a x) := by
  rw [show (fun i => if a i = 0 then (1:ℝ) else -1) =
      fun i => ((2:ℝ) • ({i | a i = 0} : Set ι).indicator (1 : ι → ℝ)) i + -1 by
      ext i; by_cases a i = 0 <;> norm_num [*],
    width_add_const, width_smul, s.width_indicator_sign g, d1_eq,
    gap_eq, gap_eq, (s.via_signFlag a).len_map, inf_comm]
  norm_num; ring

theorem signFlag_le_shift {r : ℝ} (hr : 0 ≤ r) :
    s.signFlag a x ≤ shift x r ↔
      ∀ t, (s.diagInd {i | a i = 0}).map (x.atCut t) ≤ x.atCut (t - r) := by
  rw [le_iff_atCut]
  refine forall_congr' fun t => ?_
  rw [(s.via_signFlag a).cut, atCut_shift,
    s.map_diagSign_le_iff a g (x.atCut_le t) (atCut_antitone x (sub_le_self _ hr))]

omit g in
theorem signFlag_eq_iff : s.signFlag a x = x ↔ s.signFlag a x ≤ x :=
  ⟨Eq.le, fun h => h.antisymm (by simpa using (s.via_signFlag a).map_mono h)⟩

theorem signFlag_eq_iff_splitInd :
    s.signFlag a x = x ↔ ∀ t, s.SplitInd (x.atCut t) {i | a i = 0} := by
  rw [signFlag_eq_iff, le_iff_atCut]
  refine forall_congr' fun t => ?_
  rw [(s.via_signFlag a).cut, s.splitInd_iff_diagSign a g (x.atCut_le t)]

theorem splitInd_of_separates {A : Set ι}
    (h : ∀ i ∈ A, ∀ j ∉ A, ∃ b, b i ≠ b j ∧ s.signFlag b x = x)
    (t : ℝ) :
    s.SplitInd (x.atCut t) A := by
  refine SplitInd.of_separates (x.atCut_le t) fun i hi j hj => ?_
  obtain ⟨b,ne,e⟩ := h i hi j hj
  have k := (s.signFlag_eq_iff_splitInd g x b).mp e t
  rcases (show ∀ v w : ZMod 2, v ≠ w → v = 0 ∨ w = 0 by decide) _ _ ne with e|e
  · exact ⟨_, e, fun f => ne (e.trans (Eq.symm f)), k⟩
  · exact ⟨{i | b i = 0}ᶜ, fun f => ne (Eq.trans f e.symm), fun f => f e, k.compl⟩

theorem signFlag_of_separates
    (h : ∀ i j, a i ≠ a j → ∃ b, b i ≠ b j ∧ s.signFlag b x = x) :
    s.signFlag a x = x :=
  (s.signFlag_eq_iff_splitInd g x a).mpr
    (s.splitInd_of_separates g x fun i hi j hj => h i j fun e => hj (e.symm.trans hi))


omit g [C.Length] [C.Complete] in
theorem sum_diagInd_apply {κ : Type*} [Fintype κ] (p : ι → κ)
    {y : C.El} (hy : y ∈ s.total.full) :
    ∑ k, s.diagInd {i | p i = k} y = y :=
  s.el_ext (Cut.sum_mem _ fun _ _ => by wt) hy fun i => by simp [pr_diagInd_apply]

end

variable [Fintype ι] (s : C.Stack ι) [C.Length] [C.Complete]
variable {κ : Type*} [Fintype κ]

theorem coarsen_split (p : ι → κ) (U : Set.Iic s.total.full)
    (h : ∀ k, s.SplitInd U {i | p i = k}) : (s.blocks.coarsen p).Split U := by
  let b := s.blocks.coarsen p
  refine le_antisymm (b.glue_le fun _ => inf_le_right) ?_
  intro y hy
  rw [← s.sum_diagInd_apply p (U.2 hy)]
  refine Cut.sum_mem _ fun k _ => ?_
  have e : U ⊓ b.block k ≤ b.glue fun _ => U := by
    rw [inf_comm]; exact le_iSup (fun j => b.block j ⊓ U) k
  apply e
  change _ ∈ (U : C.Cut) ⊓ ↑((s.blocks.coarsen p).block k)
  rw [Blocks.coarsen_block, coe_mask]
  exact (h k).mem hy


theorem coarsen_split_of_separates (g : C.NoTwo) (x : s.total.Flag) (p : ι → κ)
    (h : ∀ i j, p i ≠ p j → ∃ b, b i ≠ b j ∧ s.signFlag b x = x)
    (t : ℝ) : (s.blocks.coarsen p).Split (cut x t) :=
  s.coarsen_split p _ fun _ =>
    s.splitInd_of_separates g x (fun i hi j hj => h i j fun e => hj (e.symm.trans hi)) t


end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
