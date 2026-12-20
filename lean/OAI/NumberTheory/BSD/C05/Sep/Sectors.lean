module

public import OAI.NumberTheory.BSD.C05.Sep.FlagLink
public import OAI.NumberTheory.BSD.C05.Flags.Push
public import OAI.NumberTheory.ShaFiniteness.Direct.Step

/-!
# Blocks and sectors

* Compatibility of grading, splitting and coarsening with a scaling
  morphism carrying the blocks.
* For standard sectors, splitting of a flag iff it's a direct sum.
* Transfer through links, grouping the indices by a map, etc.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.ShaFiniteness

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

section

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]
variable {f : L → M} {g : M → N} {c : ℝ}
variable {a : Blocks L ι} {b : Blocks M ι} {d : Blocks N ι}

namespace Blocks

/-- All block pieces transfer under this map. -/
def Transfers (a : Blocks L ι) (f : L → M) (b : Blocks M ι) : Prop :=
  ∀ i, f (a.block i) = b.block i

private lemma map_iSup' {α : Type*} [Fintype α] (hf : Embed c f) (U : α → L) :
    f (⨆ i, U i) = ⨆ i, f (U i) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  generalize (Finset.univ : Finset α) = s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using hf.toPush.bot
  | insert i s _ h => rw [Finset.sup_insert, hf.sup, h, Finset.sup_insert]

/-- Image under a scaling morphism. -/
def viaEmbed (a : Blocks L ι) (hf : Embed c f) : Blocks M ι where
  block i := f (a.block i)
  cover := by rw [← map_iSup' hf, a.cover, hf.top]
  mass := by
    simp only [hf.len_eq, ← Finset.mul_sum, a.mass]
    exact (hf.len_eq ⊤).symm.trans (congrArg len hf.top)

lemma transfers_viaEmbed (a : Blocks L ι) (hf : Embed c f) :
    a.Transfers f (a.viaEmbed hf) := fun _ => rfl

namespace Transfers

variable (h : a.Transfers f b)
include h

lemma block (i) : f (a.block i) = b.block i := h i

lemma unique {b' : Blocks M ι} (h' : a.Transfers f b') : b = b' :=
  Blocks.ext (funext fun i => (h i).symm.trans (h' i))

lemma viaEmbed_eq (hf : Embed c f) : a.viaEmbed hf = b :=
  (a.transfers_viaEmbed hf).unique h

lemma trans (h' : b.Transfers g d) : a.Transfers (g ∘ f) d := by
  intro i; rw [comp_apply, h, h']

lemma reverse {g : M → L} (hg : LeftInverse g f) : b.Transfers g a :=
  fun i => (congrArg g (h i)).symm.trans (hg _)

variable (hf : Embed c f)
include hf

lemma glue (U : ι → L) :
    f (a.glue U) = b.glue (fun i => f (U i)) := by
  rw [Blocks.glue, Blocks.glue, map_iSup' hf]
  exact iSup_congr fun i => by rw [hf.inf, h]

lemma split {U} (hu : a.Split U) : b.Split (f U) :=
  (h.glue hf _).symm.trans (congrArg f hu)

lemma split_iff (hi : Injective f) (U) : b.Split (f U) ↔ a.Split U := by
  rw [Split, Split, ← h.glue hf, hi.eq_iff]

lemma mask (s : Set ι) :
    f (a.mask s) = b.mask s := by
  classical
  rw [mask_eq_glue, h.glue hf, mask_eq_glue]
  simp only [apply_ite f, hf.top, hf.toPush.bot]

lemma coarsen (p : ι → κ) :
    (a.coarsen p).Transfers f (b.coarsen p) :=
  fun _ => h.mask hf _

lemma mix (x : ι → F L) :
    pushF f (a.mix x) = b.mix (fun i => pushF f (x i)) := by
  apply cut_ext; intro t
  rw [hf.toPush.cut_pushF, cut_mix, h.glue hf, cut_mix]
  simp only [hf.toPush.cut_pushF]

lemma fits {x} (hx : a.Fits x) : b.Fits (pushF f x) := by
  intro t; rw [hf.toPush.cut_pushF]
  exact h.split hf (hx _)

lemma fits_iff (hi : Injective f) (x) : b.Fits (pushF f x) ↔ a.Fits x :=
  forall_congr' fun t => by rw [hf.toPush.cut_pushF, h.split_iff hf hi]

lemma flag (s) : pushF f (a.flag s) = b.flag s := by
  apply cut_ext; intro t
  rw [hf.toPush.cut_pushF, cut_flag, h.mask hf, cut_flag]

lemma add (x s) : pushF f (a.add x s) = b.add (pushF f x) s := by
  apply cut_ext; intro t
  rw [hf.toPush.cut_pushF, cut_add, h.glue hf, cut_add]
  simp only [hf.toPush.cut_pushF]

variable [LinearOrder ι]

lemma grade (U) : f (a.grade U) = b.grade (f U) := by
  rw [Blocks.grade, h.glue hf, Blocks.grade]
  simp only [hf.sup, h.mask hf]

omit h hf in
private lemma cut_grF' (b : Blocks M ι) (x) (t) :
    cut (b.grF x) t = b.grade (cut x t) :=
  (show Grade 1 b.grade from
    { nonneg := zero_le_one
      top := b.split_top.grade
      mono := b.mono_grade
      len_eq := fun u => (b.len_grade u).trans (one_mul _).symm }).toPush.cut_pushF x t

lemma grF (x) : pushF f (a.grF x) = b.grF (pushF f x) := by
  apply cut_ext; intro t
  rw [hf.toPush.cut_pushF, cut_grF', h.grade hf, cut_grF', hf.toPush.cut_pushF]

end Transfers
end Blocks
end

namespace Stage

variable {C D : Stage} [C.Full] [D.Full]

namespace Obj

variable {I J : Type} [Fintype I] [Fintype J]
variable (X : I → C.Obj)

lemma sectors_fits_pi (x : ∀ i, (X i).Flt) :
    (sectors X).Fits (Flt.pi x) := by
  intro t; rw [Flt.cut_pi]
  exact sectors_split_pi X _

lemma sectors_fits_iff_pi (x : (C.pi X).Flt) :
    (sectors X).Fits x ↔ x = Flt.pi (fun i => (eval X i).mapF x) := by
  constructor
  · intro h; apply cut_ext; intro t
    rw [Flt.cut_pi]
    simp only [Hom.cut_mapF (eval_surjective X _)]
    exact (sectors_split_iff_pi X _).mp (h t)
  · intro h; rw [h]; exact sectors_fits_pi X _

lemma sectors_flag_eq_pi (s : I → ℝ) :
    (sectors X).flag s = Flt.pi (fun i => anchor (s i)) := by
  classical
  apply cut_ext; intro t
  rw [Blocks.cut_flag, Flt.cut_pi, sectors_mask_pi]
  simp [cut_anchor]

section
variable [DecidableEq I]

lemma sectors_glue_eq_pi (U : I → (C.pi X).Cut) :
    (sectors X).glue U = Cut.pi (fun i => (single X i).comap (U i)) := by
  rw [Cut.pi_eq_iSup, Blocks.glue]
  exact iSup_congr fun i => by rw [Hom.map_comap, sectors_block_single]

lemma sectors_mix_eq_pi (x : I → (C.pi X).Flt) :
    (sectors X).mix x = Flt.pi (fun i => (single X i).comapF (x i)) := by
  apply cut_ext; intro t
  rw [Blocks.cut_mix, sectors_glue_eq_pi, Flt.cut_pi]
  simp only [Hom.cut_comapF (single_injective ..)]

lemma sectors_add_eq_pi (x : (C.pi X).Flt) (s) :
    (sectors X).add x s =
      Flt.pi (fun i => shift ((single X i).comapF x) (s i)) := by
  simp only [Blocks.add, sectors_mix_eq_pi, Hom.comapF_shift (single_injective ..)]

lemma sectors_fits_iff_pi' (x : (C.pi X).Flt) :
    (sectors X).Fits x ↔ x = Flt.pi (fun i => (single X i).comapF x) :=
  ⟨fun h => h.mix_const.symm.trans (sectors_mix_eq_pi ..),
    fun h => h.symm ▸ sectors_fits_pi X _⟩

lemma sectors_fits_iff (x : (C.pi X).Flt) :
    (sectors X).Fits x ↔ ∀ i, (eval X i).mapF x = (single X i).comapF x := by
  constructor
  · intro h i
    rw [(sectors_fits_iff_pi ..).mp h, Flt.eval_pi, Flt.single_pi]
  · intro h
    rw [sectors_fits_iff_pi]
    apply cut_ext; intro t
    rw [Flt.cut_pi]
    apply le_antisymm
    · rw [Cut.le_pi]
      intro i; rw [Hom.cut_mapF (eval_surjective _ _)]
    · rw [Cut.pi_le]
      intro i; rw [h, Hom.cut_comapF (single_injective ..), Hom.gc]

end

lemma sectors_add_pi (x : ∀ i, (X i).Flt) (s) :
    (sectors X).add (Flt.pi x) s = Flt.pi (fun i => shift (x i) (s i)) := by
  classical
  simp only [sectors_add_eq_pi, Flt.single_pi]

namespace Iso
variable {X} {V W : C.Obj} (e : V ≅ₒ W)
variable {a : Blocks V.Cut ι} {b : Blocks W.Cut ι}
variable (h : a.Transfers e.hom.map b)
include h

lemma sectors_transfers_symm : b.Transfers e.symm.hom.map a :=
  h.reverse (e.symm_hom_map)

lemma fits_mapF_iff (x : V.Flt) : b.Fits (e.mapF x) ↔ a.Fits x :=
  h.fits_iff e.embed_map (LeftInverse.injective e.symm_hom_map) x

lemma mapF_flag (s) : e.mapF (a.flag s) = b.flag s := h.flag e.embed_map s

lemma mapF_grF [LinearOrder ι] (x) : e.mapF (a.grF x) = b.grF (e.mapF x) :=
  h.grF e.embed_map x

end Iso

lemma transfers_piFiber (p : I → J) :
    ((sectors X).coarsen p).Transfers (piFiber p X).hom.map
      (sectors (fun j => C.pi (fun i : {i // p i = j} => X i))) := by
  classical
  intro j
  rw [Blocks.coarsen_block, sectors_mask_pi, piFiber_map_pi, sectors_block_pi]
  refine congrArg Cut.pi (funext fun k => ?_)
  split
  · next e =>
      rw [← Cut.pi_top]
      exact congrArg Cut.pi (funext fun i => ite_eq_left (show p i = j from i.2.trans e))
  · next e =>
      rw [← Cut.pi_bot]
      exact congrArg Cut.pi (funext fun i => ite_eq_right
        (show p i ≠ j from fun h => e (i.2.symm.trans h)))

lemma sectors_coarsen_fits_iff (p : I → J) (x : (C.pi X).Flt) :
    ((sectors X).coarsen p).Fits x ↔
      (sectors (fun j => C.pi (fun i : {i // p i = j} => X i))).Fits
        ((piFiber p X).mapF x) :=
  ((piFiber p X).fits_mapF_iff (transfers_piFiber X p) x).symm

variable {X}

lemma transfers_iso_pi {Y : I → C.Obj} (e : ∀ i, X i ≅ₒ Y i) :
    (sectors X).Transfers (Iso.pi e).hom.map (sectors Y) := by
  classical
  intro i
  rw [sectors_block_pi, Iso.pi_map_pi, sectors_block_pi]
  refine congrArg Cut.pi (funext fun j => ?_)
  split
  · exact (e j).range_hom
  · exact (e j).hom.map_bot

lemma transfers_iso_piEquiv {Y : J → C.Obj} (p : I ≃ J) (e : ∀ i, X i ≅ₒ Y (p i)) :
    ((sectors X).coarsen p).Transfers (Iso.piEquiv p e).hom.map (sectors Y) := by
  classical
  intro j
  rw [Blocks.coarsen_block, sectors_mask_pi, sectors_block_pi]
  apply Iso.piEquiv_map_pi
  intro i
  by_cases h : p i = j
  · rw [ite_eq_left (show i ∈ {i | p i = j} from h), ite_eq_left h]
    exact (e i).range_hom
  · rw [ite_eq_right (show i ∉ {i | p i = j} from h), ite_eq_right h]
    exact (e i).hom.map_bot

end Obj

namespace AddFun.Link
open Obj
variable {I : Type} [Fintype I] {X : I → C.Obj} {Y : I → D.Obj}
variable {F : AddFun C D} (s : ∀ i, F.Link (X i) (Y i))

lemma transfers_sectors : (sectors X).Transfers (pi s).cut (sectors Y) :=
  rel_sector_block s

@[xfer] lemma rel_sector_flag (w) :
    (pi s).relFlag ((sectors X).flag w) ((sectors Y).flag w) := by
  intro t
  rw [Blocks.cut_flag, Blocks.cut_flag]
  exact rel_sector_mask s _

lemma transfers_coarsen_sectors (p : I → ι) :
    ((sectors X).coarsen p).Transfers (pi s).cut ((sectors Y).coarsen p) :=
  fun _ => rel_sector_mask s _

@[xfer] lemma rel_coarsen_sector_flag (p : I → ι) (w) :
    (pi s).relFlag (((sectors X).coarsen p).flag w) (((sectors Y).coarsen p).flag w) := by
  intro t
  rw [Blocks.cut_flag, Blocks.cut_flag, Blocks.mask_coarsen, Blocks.mask_coarsen]
  exact rel_sector_mask s _

variable [F.RExact] [F.Scaling] {s}
variable {x : (C.pi X).Flt} {y : (D.pi Y).Flt}

@[xfer] lemma relFlag.sectors_grF [LinearOrder I] (h : (pi s).relFlag x y) :
    (pi s).relFlag ((sectors X).grF x) ((sectors Y).grF y) := by
  obtain ⟨_, hf⟩ := (pi s).exists_embed
  rw [relFlag_iff, ← h.eq]
  exact (transfers_sectors s).grF hf x

@[xfer] lemma relFlag.coarsen_sectors_grF [LinearOrder ι] (h : (pi s).relFlag x y) (p : I → ι) :
    (pi s).relFlag (((sectors X).coarsen p).grF x) (((sectors Y).coarsen p).grF y) := by
  obtain ⟨_, hf⟩ := (pi s).exists_embed
  rw [relFlag_iff, ← h.eq]
  exact (transfers_coarsen_sectors s p).grF hf x

end AddFun.Link
end Stage
end OAI.NumberTheory.ShaFiniteness
