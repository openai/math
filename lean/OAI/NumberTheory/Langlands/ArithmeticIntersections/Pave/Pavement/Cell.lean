module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.RealizationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Corners

/-!
# Cells in a pavement

Use jet flags at a pair of sites as prefix and suffix flags. Cells are
formed by taking jet intervals on all coordinates simultaneously.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
open Set

namespace Pavement

variable {ι S L : Type} [CompleteLattice L] (P : Pavement ι S L)

def cell (b : Block) (s t : ι → S) (u v : ι → ℝ) : L :=
  P.rect b ⊓ ⨅ i, (P.jet b i (s i) (v i) ⊓ P.jet b i (t i) (1 - u i))

lemma tile_le_rect (b : Block) (s y) : P.tile b s y ≤ P.rect b := inf_le_left
lemma cell_le_rect (b : Block) (s t u v) : P.cell b s t u v ≤ P.rect b := inf_le_left

lemma tile_le (b : Block) (s y) (i) :
    P.tile b s y ≤ P.jet b i (s i) (y i) :=
  inf_le_right.trans (iInf_le _ i)

lemma cell_le (b : Block) (s t u v) (i) :
    P.cell b s t u v ≤ (P.jet b i (s i) (v i) ⊓ P.jet b i (t i) (1 - u i)) :=
  inf_le_right.trans (iInf_le _ i)

namespace Valid

variable [Fintype ι] [Ranked L] {P : Pavement ι S L} {w : ℝ} (R : P.Valid w)
  {b c : Block}

include R

lemma tile_mono (hb : b.Weak w) (hc : c.Weak w) (h : b ≤ c)
    (s : ι → S) {y z : ι → ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 1) :
    P.tile b s y ≤ P.tile c s z :=
  inf_le_inf (R.mono hb hc h) <|
    iInf_mono fun i => R.jet_mono hb hc h _ _ (hy i) (hyz i) (hz i)

lemma tile_one (hb : b.Weak w) (s : ι → S) : P.tile b s 1 = P.rect b :=
  (P.tile_le_rect ..).antisymm
    (le_inf le_rfl <| le_iInf fun i => (R.jet_one hb i _).ge)

lemma cell_mono (hb : b.Weak w) (hc : c.Weak w) (h : b ≤ c)
    (s t : ι → S) {u v u' v' : ι → ℝ}
    (hu' : 0 ≤ u') (hu'u : u' ≤ u) (hu : u ≤ 1)
    (hv : 0 ≤ v) (hvv' : v ≤ v') (hv' : v' ≤ 1) :
    P.cell b s t u v ≤ P.cell c s t u' v' :=
  inf_le_inf (R.mono hb hc h) <| iInf_mono fun i =>
    inf_le_inf (R.jet_mono hb hc h _ _ (hv i) (hvv' i) (hv' i))
      (R.jet_mono hb hc h _ _ (sub_nonneg.mpr (hu i)) (sub_le_sub_left (hu'u i) _)
        (sub_le_self _ (hu' i)))

lemma cell_zero (hb : b.Weak w) (s t : ι → S) (y) :
    P.cell b s t 0 y = P.tile b s y := by
  simp only [cell, tile, Pi.zero_apply, sub_zero, R.jet_one hb]
  exact le_antisymm (inf_le_inf le_rfl (iInf_mono fun _ => inf_le_left))
    (le_inf inf_le_left (le_iInf fun i => le_inf (P.tile_le _ _ _ i) inf_le_left))

variable [CutOK L]

lemma jet_disjoint (hb : b.Weak w) (i : ι) {s t : S} (hst : s ≠ t)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v ≤ 1) :
    Disjoint (P.jet b i s u) (P.jet b i t v) := by
  have hinj : Function.Injective (fun z : Bool => if z then s else t) := by
    rintro (_|_) (_|_) <;> simp [hst, hst.symm]
  exact disjoint_of_sum (R.jet_direct hb i hinj (fun z => if z then u else v)
    (by rintro (_|_) <;> assumption) (by simpa))

lemma cell_disjoint (hb : b.Weak w) (i : ι) {s t : ι → S} (hst : s i ≠ t i)
    {u v u' v' : ι → ℝ} (hv : 0 ≤ v i) (hu' : u' i ≤ 1) (h : v i ≤ u' i) :
    Disjoint (P.cell b s t u v) (P.cell b s t u' v') :=
  (R.jet_disjoint hb i hst hv (sub_nonneg.mpr hu') (by linarith)).mono
    ((P.cell_le _ _ _ _ _ i).trans inf_le_left)
    ((P.cell_le _ _ _ _ _ i).trans inf_le_right)


lemma rk_cell (hb : b.Weak w) {s t : ι → S} (hst : ∀ i, s i ≠ t i)
    {u v : ι → ℝ} (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    rk (P.cell b s t u v) = rk (P.rect b) * ∏ i, max (v i - u i) 0 :=
  rk_cell_of_lower _ _
    (fun i s _ hu _ hv h => R.jet_mono hb hb le_rfl i s hu.1 h hv.2)
    (R.jet_one hb)
    (fun s _ hy => R.rank_le_tile hb s hy)
    s t
    (fun i _ h => R.jet_disjoint hb i (hst i) h.1 (sub_nonneg.mpr h.2) (by simp))
    hu hv

omit [CutOK L] in
lemma other (s : ι → S) : ∃ t : ι → S, ∀ i, s i ≠ t i := by
  have := R.sites
  choose t ht using fun i => exists_ne (s i)
  exact ⟨t, fun i => (ht i).symm⟩

lemma rk_tile (hb : b.Weak w) (s : ι → S) {y : ι → ℝ} (hy : y ∈ Icc 0 1) :
    rk (P.tile b s y) = rk (P.rect b) * ∏ i, y i := by
  obtain ⟨t, ht⟩ := R.other s
  rw [← R.cell_zero hb s t, R.rk_cell hb ht (left_mem_Icc.mpr zero_le_one) hy]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.zero_apply, sub_zero]; exact max_eq_left (hy.1 i)

end Valid
end Pavement
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
