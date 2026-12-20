module
public import OAI.NumberTheory.ShaFiniteness.Flags.Levels
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw

/-! Grids with prescribed endpoints; scaling grids. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Set

variable {X : Type*} [Flags X] [CutTheory X] [ScoreTheory X] {x : X}

lemma Simple.levels_cap (hx : Simple x) {a b : ℝ} (hab : a ≤ b) (h : InCap a b x) :
    ∃ g : Levels, g.lo = a ∧ g.hi = b ∧ g.Supports x := by
  obtain ⟨g,hg⟩ := hx.levels
  let S := insert a (insert b (range g ∩ Icc a b))
  have sub : S ⊆ Icc a b :=
    insert_subset_iff.mpr ⟨left_mem_Icc.mpr hab,
      insert_subset_iff.mpr ⟨right_mem_Icc.mpr hab, inter_subset_right⟩⟩
  have fin : S.Finite := (((finite_range _).inter_of_left _).insert b).insert a
  obtain ⟨k,hk⟩ := Levels.exists_range fin (insert_nonempty ..)
  have mem (i) : k i ∈ S := hk ▸ mem_range_self i
  obtain ⟨i,hi⟩ : a ∈ range k := by rw [hk]; exact Or.inl rfl
  obtain ⟨j,hj⟩ : b ∈ range k := by rw [hk]; exact Or.inr (Or.inl rfl)
  refine ⟨k,
    le_antisymm ((k.lo_le i).trans_eq hi) (sub (mem 0)).1,
    le_antisymm (sub (mem _)).2 (hj ▸ k.le_hi j), ?_⟩
  intro s t eq
  have low : s ≤ a ↔ t ≤ a := by rw [← hi]; exact eq i
  have high : s ≤ b ↔ t ≤ b := by rw [← hj]; exact eq j
  by_cases la : s ≤ a
  · rw [h.cut_top la, h.cut_top (low.mp la)]
  by_cases lb : s ≤ b
  swap
  · rw [h.cut_bot (not_le.mp lb), h.cut_bot (not_le.mp (mt high.mpr lb))]
  apply hg
  intro p
  rcases le_total (g p) a with e | e
  · exact iff_of_false (fun l => la (l.trans e)) (fun l => la (low.mpr (l.trans e)))
  rcases le_total b (g p) with f | f
  · exact iff_of_true (lb.trans f) ((high.mp lb).trans f)
  obtain ⟨p',he⟩ : g p ∈ range k := by
    rw [hk]
    exact Or.inr (Or.inr ⟨mem_range_self p, e, f⟩)
  rw [← he]
  exact eq p'

namespace Levels
variable (g : Levels) {c : ℝ}

def scale (hc : 0 < c) : Levels where
  n := g.n
  val i := c * g i
  strictMono _ _ h := mul_lt_mul_of_pos_left (g.strictMono h) hc

lemma scale_val (hc : 0 < c) (i : Fin (g.n+1)) :
    g.scale hc i = c * g i := rfl

lemma jump_scale (hc : 0 < c) (i : Fin g.n) :
    (g.scale hc).jump i = c * g.jump i :=
  (mul_sub ..).symm

omit [CutTheory X] [ScoreTheory X] in
lemma Supports.scale {g} (h : Supports g x) (hc : 0 < c) :
    (g.scale hc).Supports (dil c x) := by
  intro s t eq
  rw [cut_dil hc, cut_dil hc]
  apply h
  intro i
  rw [div_le_iff₀' hc, div_le_iff₀' hc]
  exact eq i

end Levels
end OAI.NumberTheory.ShaFiniteness
