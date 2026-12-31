module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Allowance
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Buoy

/-!
# Pixel: uniform bar anchors

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Studio Scale Real  Set Filter Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

open scoped Slices
variable {I : ℕ → Type}


def ClearBox (a : ℝ) (x : Anchor K) : Prop :=
  ∀ z, 0 < x z → x z ≤ a ∧ exp |z.1.toAdd| ≤ a

lemma allow_clear {x : Buoy I K} (h : x.Floats) :
    ∀ᶠ A : Allowance in atTop, ∀ᶠ n in uf.f, ∀ i, ClearBox (A n) (x.a n i) := by
  obtain ⟨_,q,b⟩ := h
  filter_upwards [allow_uniform q] with A a
  filter_upwards [b,a] with n b a i z hz
  exact ⟨(b i z hz).1.trans a,(b i z hz).2.trans a⟩

/-- A closed bar anchor of radius e * a. -/
def tile (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (a : ℝ) : Anchor K :=
  Anchor.bar K (-(1 + log a)) (1 + log a) a

variable {a : ℝ}

lemma tile_nn (o : 1 ≤ a) : 0 ≤ tile K a := by
  intro z
  simp only [tile, Anchor.bar_apply, Voice.zero_apply]
  split <;> linarith


lemma tile_hit {z : TimeGroup K} (h : exp |z.1.toAdd| ≤ a) : tile K a z = a := by
  rw [tile, Anchor.bar_apply, ite_eq_left]
  exact abs_le.mp (le_trans ((le_log_iff_exp_le ((exp_pos _).trans_le h)).mpr h)
    (le_add_of_nonneg_left zero_le_one))

lemma tile_bounds (o : 1 ≤ a) :
    a ≤ Anchor.width (tile K a) ∧ |Anchor.width (tile K a)| ≤ 2 * a * a := by
  have l := log_nonneg o
  have u := log_le_sub_one_of_pos (zero_lt_one.trans_le o)
  have s : 0 ≤ a := zero_le_one.trans o
  rw [tile, Anchor.width_bar, max_eq_left (by linarith), abs_of_nonneg
    (mul_nonneg (by linarith) s)]
  exact ⟨le_mul_of_one_le_left s (by linarith),
    mul_le_mul_of_nonneg_right (by linarith) s⟩

lemma tile_clear : ClearBox (exp 1 * a) (tile K a) := by
  intro z
  rw [tile, Anchor.bar_apply]
  split
  · rename_i h
    intro p
    refine ⟨le_mul_of_one_le_left p.le (one_le_exp zero_le_one),
      (exp_le_exp.mpr (abs_le.mpr h)).trans ?_⟩
    rw [exp_add,exp_log p]
  simp

lemma ClearBox.le_tile (o : 1 ≤ a) {x : Anchor K} (h : ClearBox a x) : x ≤ tile K a := by
  intro z
  rcases le_or_gt (x z) 0 with w|w
  · exact w.trans (tile_nn o z)
  rw [tile_hit (h z w).2]
  exact (h z w).1


def raft (A : Allowance) : Buoy I K where
  a n _ := tile K (A n)
  nonneg n _ := tile_nn (A.one_le n)
  qp := (((RowQP.const 2).mul A.rows).mul A.rows).of_abs_le
    (.of_forall fun n _ => (tile_bounds (A.one_le n)).2)

lemma raft_floats (A : Allowance) : (raft A : Buoy I K).Floats := by
  obtain ⟨_,q,h⟩ := (RowQP.const (I := I) (exp 1)).mul A.rows
  refine ⟨_,q,?_⟩
  filter_upwards [h] with n h i z hz
  have t := tile_clear (a := A n) z hz
  have le := (le_abs_self _).trans (h i)
  exact ⟨t.1.trans le,t.2.trans le⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
