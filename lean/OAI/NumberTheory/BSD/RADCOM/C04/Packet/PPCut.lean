module
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection

/-!
# Transport helpers for PP functors
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.PacketRF
open Sheet

variable {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
    {X Y : C.Ob} {f : C.Arr} {u v : C.Cut}

lemma lat_cut (X : C.Ob) :
    LatMapOn ⊥ X.full ⊥ (F.ob X).full F.cut where
  lo := F.cut_bot
  hi := F.cut_fullT X
  inf hu hv := F.cut_infT hu.2 hv.2
  sup _ _ := F.cut_sup ..

lemma pp_le (hu : u ≤ X.full) : F.cut u ≤ (F.ob X).full :=
  (F.cut_mono hu).trans (F.cut_fullT _).le

lemma pp_map_le (hf : f :ₒ X ⟶ Y) (hu : u ≤ X.full) (h : f.map u ≤ v) :
    (F.arr f).map (F.cut u) ≤ F.cut v := by
  rw [← F.cut_mapT (hf.src.symm ▸ hu)]
  exact F.cut_mono h

lemma pp_map_eq (hf : f :ₒ X ⟶ Y) (hu : u ≤ X.full) (h : f.map u = v) :
    (F.arr f).map (F.cut u) = F.cut v := by
  rw [← F.cut_mapT (hf.src.symm ▸ hu), h]

lemma pp_inf (hf : f :ₒ X ⟶ Y) (hu : u ≤ Y.full) (h : u ⊓ f.im = ⊥) :
    F.cut u ⊓ (F.arr f).im = ⊥ := by
  rw [← F.cut_imT, ← F.cut_infT hu (hf.tgt ▸ f.im_le_full), h, F.cut_bot]

variable [F.Reflects]

lemma inj_cut (X : C.Ob) :
    Set.InjOn F.cut (Set.Icc ⊥ X.full) :=
  fun _ hu _ hv => (F.cut_injT hu.2 hv.2).mp

lemma pp_map_le_iff (hf : f :ₒ X ⟶ Y) (hu : u ≤ X.full) (hv : v ≤ Y.full) :
    (F.arr f).map (F.cut u) ≤ F.cut v ↔ f.map u ≤ v := by
  rw [← F.cut_mapT (hf.src.symm ▸ hu)]
  exact F.cut_le_cutT (hf.tgt ▸ f.map_le_full _) hv

lemma pp_map_eq_iff (hf : f :ₒ X ⟶ Y) (hu : u ≤ X.full) (hv : v ≤ Y.full) :
    (F.arr f).map (F.cut u) = F.cut v ↔ f.map u = v := by
  rw [← F.cut_mapT (hf.src.symm ▸ hu)]
  exact F.cut_injT (hf.tgt ▸ f.map_le_full _) hv

lemma pp_inf_iff (hf : f :ₒ X ⟶ Y) (hu : u ≤ Y.full) :
    F.cut u ⊓ (F.arr f).im = ⊥ ↔ u ⊓ f.im = ⊥ := by
  rw [← F.cut_imT, ← F.cut_infT hu (hf.tgt ▸ f.im_le_full), ← F.cut_bot]
  exact F.cut_injT (inf_le_left.trans hu) bot_le

end OAI.NumberTheory.BSD.RADCOM.PacketRF
