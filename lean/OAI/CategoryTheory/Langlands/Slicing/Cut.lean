module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Quantizing area
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open MeasureTheory Set Filter Topology
open scoped symmDiff

def area : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure area := by
  rw [isProbabilityMeasure_iff, area, Measure.restrict_apply_univ]; simp

lemma area_real (s) : area.real s = volume.real (s ∩ Ioc 0 1) :=
  measureReal_restrict_apply' measurableSet_Ioc

lemma area_line (x : ℝ) : area.real (Iic x) = max (min x 1) 0 := by
  have e : Iic x ∩ Ioc 0 1 = Ioc 0 (min x 1) := by
    ext; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
  rw [area_real, e, Real.volume_real_Ioc, sub_zero]

abbrev Grid := ℕ+

namespace Grid
variable (g : Grid)

abbrev Cell := Fin g.val

def left (i : Cell g) : ℝ := (i.val : ℝ) / g.val
def right (i : Cell g) : ℝ := ((i.val : ℝ) + 1) / g.val
def width : ℝ := 1 / g.val

lemma gap (i) : g.right i - g.left i = g.width := by
  unfold left right width
  rw [add_div]; ring

lemma zero_le (i) : 0 ≤ g.left i := by unfold left; positivity

lemma le_one (i) : g.right i ≤ 1 := by
  rw [right, div_le_one (by positivity)]
  exact_mod_cast i.isLt

lemma unique {x : ℝ} {i j} (hi : x ∈ Ioc (g.left i) (g.right i))
    (hj : x ∈ Ioc (g.left j) (g.right j)) : i = j := by
  have h {i j : g.Cell} (e : i < j) : g.right i ≤ g.left j :=
    div_le_div_of_nonneg_right (by exact_mod_cast e) (by positivity)
  rcases lt_trichotomy i j with e|e|e
  · exact (hj.1.not_ge (hi.2.trans (h e))).elim
  · exact e
  · exact (hi.1.not_ge (hj.2.trans (h e))).elim

lemma exists_cell {x : ℝ} (hx : x ∈ Ioc 0 1) :
    ∃ i, x ∈ Ioc (g.left i) (g.right i) := by
  have p : (0 : ℝ) < g.val := by positivity
  let i := ⌈x * g.val⌉₊
  have e : 0 < i := Nat.ceil_pos.mpr (mul_pos hx.1 p)
  have le : i ≤ g.val := Nat.ceil_le.mpr <| mul_le_of_le_one_left p.le hx.2
  refine ⟨⟨i-1,by omega⟩,(div_lt_iff₀ p).mpr ?_,(le_div_iff₀ p).mpr ?_⟩
  · exact Nat.lt_ceil.mp (show i-1 < i by omega)
  · simpa [Nat.cast_sub e] using Nat.le_ceil (x*g.val)

open scoped Classical in
def digit (x : ℝ) : g.Cell :=
  if h : x ∈ Ioc 0 1 then (g.exists_cell h).choose else 0

lemma inside {x : ℝ} (hx : x ∈ Ioc 0 1) :
    x ∈ Ioc (g.left (g.digit x)) (g.right (g.digit x)) := by
  rw [digit, dite_eq_left hx]
  exact (g.exists_cell hx).choose_spec

def coat (s : Set g.Cell) : Set ℝ := g.digit ⁻¹' s

def fraction (s : Set g.Cell) : ℝ := s.ncard / (g.val : ℝ)

lemma area_coat (s : Set g.Cell) : area.real (g.coat s) = g.fraction s := by
  classical
  let u i := Ioc (g.left i) (g.right i)
  have e : g.coat s ∩ Ioc 0 1 = ⋃ i ∈ s.toFinset, u i := by
    ext x
    simp only [mem_iUnion, mem_toFinset, exists_prop]
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨_,hx,g.inside h⟩
    · rintro ⟨i,hx,h⟩
      have h' : x ∈ Ioc 0 1 := ⟨(g.zero_le i).trans_lt h.1,h.2.trans (g.le_one i)⟩
      refine ⟨?_,h'⟩
      change g.digit x ∈ s
      rwa [g.unique (g.inside h') h]
  have vol (i) : volume.real (u i) = g.width := by
    rw [show u i = _ from rfl, Real.volume_real_Ioc, g.gap,
      max_eq_left (by unfold width; positivity)]
  have pw : (s.toFinset : Set g.Cell).PairwiseDisjoint u :=
    fun _ _ _ _ ne => disjoint_left.mpr fun _ h h' => ne (g.unique h h')
  rw [area_real, e, measureReal_biUnion_finset pw (fun _ _ => measurableSet_Ioc)
    (fun _ _ => measure_Ioc_lt_top.ne)]
  simp only [vol, Finset.sum_const, nsmul_eq_mul]
  rw [← ncard_eq_toFinset_card']
  exact mul_one_div _ _

def error (s : Set g.Cell) (B : Set ℝ) : ℝ := area.real (g.coat s ∆ B)

lemma err_univ : g.error univ univ = 0 := by simp [error,coat]

lemma err_empty : g.error ∅ ∅ = 0 := by simp [error,coat]

lemma err_compl s B : g.error sᶜ Bᶜ = g.error s B := by
  unfold error
  rw [show g.coat sᶜ = (g.coat s)ᶜ from rfl, compl_symmDiff_compl]

lemma err_inter s t B C :
    g.error (s ∩ t) (B ∩ C) ≤ g.error s B + g.error t C := by
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  rw [show g.coat (s ∩ t) = g.coat s ∩ g.coat t from rfl]
  rintro x
  simp only [Set.mem_symmDiff, mem_inter_iff, mem_union]
  tauto

lemma err_close s B :
    |g.fraction s - area.real B| ≤ g.error s B := by
  rw [← area_coat]
  refine abs_sub_le_iff.mpr ⟨?_,?_⟩
  · exact (le_measureReal_sdiff (by finiteness)).trans (measureReal_mono subset_union_left)
  · exact (le_measureReal_sdiff (by finiteness)).trans (measureReal_mono subset_union_right)

end Grid

end OAI.CategoryTheory.Langlands.Slicing
