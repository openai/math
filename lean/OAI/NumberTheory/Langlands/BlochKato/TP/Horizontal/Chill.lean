module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Backs.Carriage

/-!
# Cold storage at a fixed edge

Horizontal comparison core, TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio DC Function


open Fabric Scale Filter
open scoped Studio.RowGrowth

variable {I : Batch}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {p : Panel K} {e : HS I K}
  {R : Type} [Ring R] {F : Fabric R (HD I K)}
  {x y : ℕ} {S : Finset (Place ℚ)}

variable [PaletteAPI K] {aux : Place ℚ → Place ℚ}

lemma cold_edge [ForestTheorem] (U : p.Use F)
    (xy : x ≠ y) (bx : p.b x = 1) (by' : p.b y = 1) (hS : S.Nonempty)
    (he : e.Familiar p.P)
    {s : HB I} (hs : 1 ≪ₚ s) :
    (F.slot {seam x y e} (-badge S x s)).Van 0 := by
  obtain ⟨k,hk,g⟩ := he.guided xy
  have k1 := (hk.trans_pico hs).add_left hs
  have one : (1 : HB I) ≤ S.card := by rw [← Nat.cast_one]; exact Nat.mono_cast hS.card_pos
  have price : k ≤ - (1 + -(S.card * s)) := by
    rw [← sub_eq_add_neg, neg_sub, le_sub_iff_add_le]
    exact k1.le.trans (le_mul_of_one_le_left hs.nonneg one)
  have st := (g.plain (hot:=false) U).stock le_rfl
  rw [mul_one] at st
  suffices c : (F.slot {seam x y e} (-badge S x s + 0)).AtLeast 1 by
    rw [add_zero] at c
    exact c _ (by decide)
  refine st.cold_root U.loom.bounds _ (by simp [badge]) trivial
    (Set.subset_univ _) ?_ ?_
  · simpa [headroom, Panel.bed, polarity, Bed.w, badge, Bed.shift_mark, bx] using price
  · intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    simp [headroom, Panel.bed, polarity, Bed.w, badge, Bed.shift_mark, by', xy]


end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
