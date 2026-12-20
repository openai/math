module

public import OAI.NumberTheory.BSD.C14.Box.PlaceDefs
public import OAI.NumberTheory.BSD.C14.Dual.PlaceDefs
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
public import OAI.NumberTheory.ShaFiniteness.Direct.Blocks
import OAI.NumberTheory.BSD.C14.Box.PlaceLength
import OAI.NumberTheory.BSD.C14.Box.PlaceSpec
import OAI.NumberTheory.BSD.C14.Register.BlockEmbed
import OAI.NumberTheory.BSD.C14.Tape.Tensor
import OAI.NumberTheory.BSD.C09.Rect

/-!
# Products with sectors

On `B ⊗ D`, mix a list of dual cuts on D using any direct decomposition
of B as sector selector (`Bundle.dmix`). Likewise at a place, using
the specialized sectors (`Place.dmix`). If specialization keeps the
sectors spanning, then this local operation obeys the same length and
lattice identities as the generic one. In particular both mixing
operations scale distances as a weighted sum, with weights given by
the **generic** sector lengths.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen


namespace OAI.NumberTheory.BSD.AC

variable {A : AC} [A.Tensor] {ι : Type*} [Fintype ι]

namespace Bundle

variable (B D : A.Bundle) (b : Blocks B.DCut ι)

/-- Product with sectors. -/
def dmix (X : ι → D.DCut) : (B ⊗ᵦ D).DCut :=
  ⨆ i, b.block i ⊗ᵈ X i

open C14.Loom

theorem dmix_mono : Monotone (B.dmix D b) :=
  fun _ _ h => iSup_mono fun i => (grid B D).box_mono le_rfl (h i)

theorem dmix_sup (X Y : ι → D.DCut) :
    B.dmix D b (fun i => X i ⊔ Y i) = B.dmix D b X ⊔ B.dmix D b Y := by
  unfold dmix
  rw [← iSup_sup_eq]
  exact iSup_congr fun _ => (grid B D).box_sup_right ..

theorem dmix_iSup {κ : Sort*} (X : κ → ι → D.DCut) :
    B.dmix D b (fun i => ⨆ j, X j i) = ⨆ j, B.dmix D b (X j) := by
  unfold dmix
  rw [iSup_comm]
  exact iSup_congr fun _ => (grid B D).box_iSup_right ..

theorem dmix_inf (X Y : ι → D.DCut) :
    B.dmix D b (fun i => X i ⊓ Y i) = B.dmix D b X ⊓ B.dmix D b Y := by
  have h (X : ι → D.DCut) (i : ι) :
      b.block i ⊗ᵈ X i ≤ (Mosaic.blocks (grid B D) b).block i :=
    (grid B D).box_le_left ..
  unfold dmix
  rw [Blocks.iSup_inf _ (h X) (h Y)]
  exact iSup_congr fun _ => (grid B D).box_inf_right ..

theorem dmix_const (x : D.DCut) :
    B.dmix D b (fun _ => x) = ⊤ ⊗ᵈ x := by
  rw [← b.cover]
  exact ((grid B D).box_iSup_left ..).symm

variable (X Y : ι → D.DCut)

theorem len_dmix : len (B.dmix D b X) = ∑ i, len (b.block i) * len (X i) :=
  Mosaic.len_boxes (grid B D) b X

theorem gap_dmix :
    gap (B.dmix D b X) (B.dmix D b Y) = ∑ i, len (b.block i) * gap (X i) (Y i) := by
  rw [gap, ← dmix_inf, len_dmix, len_dmix, ← Finset.sum_sub_distrib]
  simp_rw [gap, mul_sub]

theorem dist_dmix :
    dist (B.dmix D b X) (B.dmix D b Y) = ∑ i, len (b.block i) * dist (X i) (Y i) := by
  simp_rw [dist_eq_d1, d1, gap_dmix, mul_add, Finset.sum_add_distrib]

end Bundle

namespace Place

variable [A.TorsionComplete] (v : A.Place) (t : ℝ) (B D : A.Bundle) (b : Blocks B.DCut ι)

def dmix (U : ι → (v.RL t D).DCut) : (v.RL t (B ⊗ᵦ D)).DCut :=
  ⨆ i, v.dbox t B D (v.dspec t B (b.block i)) (U i)

def dspecBlocks (hb : (⨆ i, v.dspec t B (b.block i)) = ⊤) :
    Blocks (v.RL t B).DCut ι where
  block i := v.dspec t B (b.block i)
  cover := hb
  mass := by
    simp_rw [len_dspec]
    rw [← Finset.mul_sum, b.mass]
    simpa only [total, dspec_top] using (v.len_dspec t B ⊤).symm

@[simp] theorem block_dspecBlocks (hb) (i : ι) :
    (v.dspecBlocks t B b hb).block i = v.dspec t B (b.block i) := rfl

theorem dmix_mono : Monotone (v.dmix t B D b) :=
  fun _ _ h => iSup_mono fun i => v.dbox_mono t B D le_rfl (h i)

variable [BarePlace.EvalGap]

theorem dmix_sup (U V : ι → (v.RL t D).DCut) :
    v.dmix t B D b (fun i => U i ⊔ V i) = v.dmix t B D b U ⊔ v.dmix t B D b V := by
  unfold dmix
  rw [← iSup_sup_eq]
  exact iSup_congr fun i => (v.stretch_dbox_dspec_left t B D (b.block i)).sup ..

theorem dmix_iSup {κ : Sort*} (U : κ → ι → (v.RL t D).DCut) :
    v.dmix t B D b (fun i => ⨆ j, U j i) = ⨆ j, v.dmix t B D b (U j) := by
  unfold dmix
  rw [iSup_comm]
  refine iSup_congr fun i => ?_
  have h := v.stretch_dbox_dspec_left t B D (b.block i)
  exact map_iSup_of_continuous (continuous_of_len_scale h.inf
    (v.len_dbox_dspec_left t B D (b.block i))) (v.dbox_bot_right ..) h.sup _

private theorem cyl :
    Embed D.rank (fun U => v.dbox t B D U ⊤) where
  nonneg := D.rank_nonneg
  top := v.dbox_top ..
  mono := (v.stretch_dbox_top_right t B D).mono
  len_eq _ := (v.len_dbox_top_right ..).trans (mul_comm ..)
  inf _ _ := v.dbox_inf_left ..

variable (hb : (⨆ i, v.dspec t B (b.block i)) = ⊤)
include hb
variable (U V : ι → (v.RL t D).DCut)

private theorem box_le (i : ι) :
    v.dbox t B D (v.dspec t B (b.block i)) (U i) ≤
      ((cyl v t B D).blocks (v.dspecBlocks t B b hb)).block i :=
  v.dbox_mono t B D le_rfl le_top

theorem dmix_inf :
    v.dmix t B D b (fun i => U i ⊓ V i) = v.dmix t B D b U ⊓ v.dmix t B D b V := by
  unfold dmix
  rw [Blocks.iSup_inf _ (box_le v t B D b hb U) (box_le v t B D b hb V)]
  exact iSup_congr fun _ => v.dbox_inf_right ..

theorem len_dmix :
    len (v.dmix t B D b U) = ∑ i, len (b.block i) * len (U i) := by
  rw [dmix, Blocks.len_iSup _ (box_le v t B D b hb U)]
  simp_rw [len_dbox_dspec_left]

theorem dmix_const (u : (v.RL t D).DCut) :
    v.dmix t B D b (fun _ => u) = v.dbox t B D ⊤ u := by
  refine eq_of_len_eq (iSup_le fun i => v.dbox_mono t B D le_top le_rfl) ?_
  rw [v.len_dmix t B D b hb, ← Finset.sum_mul, b.mass, len_dbox_top_left,
    total, DCut.len_top]
  rfl

theorem gap_dmix :
    gap (v.dmix t B D b U) (v.dmix t B D b V) = ∑ i, len (b.block i) * gap (U i) (V i) := by
  rw [gap, ← v.dmix_inf t B D b hb, v.len_dmix t B D b hb, v.len_dmix t B D b hb,
    ← Finset.sum_sub_distrib]
  simp_rw [gap, mul_sub]

theorem dist_dmix :
    dist (v.dmix t B D b U) (v.dmix t B D b V) = ∑ i, len (b.block i) * dist (U i) (V i) := by
  simp_rw [dist_eq_d1, d1, v.gap_dmix t B D b hb, mul_add, Finset.sum_add_distrib]

theorem dspec_dmix (X : ι → D.DCut) :
    v.dspec t (B ⊗ᵦ D) (B.dmix D b X) = v.dmix t B D b (fun i => v.dspec t D (X i)) := by
  symm
  apply eq_of_len_eq
  · refine iSup_le fun i => ?_
    rw [← dspec_tens]
    exact v.dspec_mono t (B ⊗ᵦ D) (le_iSup (fun j => b.block j ⊗ᵈ X j) i)
  · rw [v.len_dmix t B D b hb, len_dspec, B.len_dmix, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [len_dspec, mul_left_comm]

end Place
end OAI.NumberTheory.BSD.AC
