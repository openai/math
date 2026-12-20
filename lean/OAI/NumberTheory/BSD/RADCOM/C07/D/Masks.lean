module

public import OAI.NumberTheory.BSD.RADCOM.C07.D.Base
public import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import Mathlib.Tactic.Abel

/-!
# Boolean operations on mask projectors

General predicate `Masks`. Use `(hF.masks B w).ker_union hm hn` etc.
(for `hF : F.Base`). Local instance later.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Ob Arr Set
open scoped symmDiff

/-- Boolean family of projectors. -/
structure Masks {C : Sheet} {α : Type*} [MeasurableSpace α]
    (X : C.Ob) (f : Set α → C.Arr) : Prop where
  on (m) : f m :ₒ X ⟶ X
  univ : f univ = X.id
  compl {m} (hm : MeasurableSet m) : f (mᶜ) = X.id - f m
  inter {m n} (hm : MeasurableSet m) (hn : MeasurableSet n) :
    f (m ∩ n) = f m ⊚ f n

namespace Masks

variable {C : Sheet} {α : Type*} [MeasurableSpace α]
  {X : C.Ob} {f : Set α → C.Arr} (h : Masks X f)
  {m n : Set α}
include h

theorem proj (hm : MeasurableSet m) : (f m).Proj X :=
  ⟨h.on _, by rw [← h.inter hm hm, inter_self]⟩

theorem compl_rest (hm : MeasurableSet m) : f (mᶜ) = (f m).rest := by
  rw [h.compl hm, rest, (h.on m).src]

theorem im_compl (hm : MeasurableSet m) : (f (mᶜ)).im = (f m).ker := by
  rw [h.compl_rest hm, (h.proj hm).im_rest]


theorem ker_compl (hm : MeasurableSet m) : (f (mᶜ)).ker = (f m).im := by
  rw [← h.im_compl hm.compl, compl_compl]

theorem empty : f ∅ = X.zero X := by
  rw [← compl_univ, h.compl .univ, h.univ]
  exact Arr.ext (by wt) (by wt) fun x => by rwₒ [sub_apply, sub_self, zero_apply]

theorem commute (hm : MeasurableSet m) (hn : MeasurableSet n) :
    f m ⊚ f n = f n ⊚ f m := by
  rw [← h.inter hm hn, ← h.inter hn hm, inter_comm]

theorem map_im_le (hm : MeasurableSet m) (hn : MeasurableSet n) :
    (f m).map (f n).im ≤ (f n).im := by
  rw [← im_comp, h.commute hm hn]; exact im_comp_le_im ..

theorem map_ker_le (hm : MeasurableSet m) (hn : MeasurableSet n) :
    (f m).map (f n).ker ≤ (f n).ker := by
  rw [← h.im_compl hn]; exact h.map_im_le hm hn.compl

theorem im_inter (hm : MeasurableSet m) (hn : MeasurableSet n) :
    (f (m ∩ n)).im = (f m).im ⊓ (f n).im := by
  rw [h.inter hm hn]
  exact ((h.proj hm).on_im.comp (h.proj hn).on_im (h.map_im_le hm hn)).im

theorem ker_union (hm : MeasurableSet m) (hn : MeasurableSet n) :
    (f (m ∪ n)).ker = (f m).ker ⊓ (f n).ker := by
  rw [← h.im_compl (hm.union hn), compl_union,
    h.im_inter hm.compl hn.compl, h.im_compl hm, h.im_compl hn]

theorem im_mono (hm : MeasurableSet m) (hn : MeasurableSet n) (hmn : m ⊆ n) :
    (f m).im ≤ (f n).im := by
  rw [← inf_eq_left, ← h.im_inter hm hn, inter_eq_self_of_subset_left hmn]

theorem ker_anti (hm : MeasurableSet m) (hn : MeasurableSet n) (hmn : m ⊆ n) :
    (f n).ker ≤ (f m).ker := by
  rw [← h.im_compl hm, ← h.im_compl hn]
  exact h.im_mono hn.compl hm.compl (compl_subset_compl.mpr hmn)

theorem sdiff (hm : MeasurableSet m) (hn : MeasurableSet n) :
    f (m \ n) = f m - f (m ∩ n) := by
  have := h.on
  rw [sdiff_eq, h.inter hm hn.compl, h.compl hn, h.inter hm hn]
  exact Arr.ext (by wt) (by wt) fun x => by
    rwₒ [comp_apply, sub_apply, sub_apply, comp_apply, map_sub, apply_id]


theorem union (hm : MeasurableSet m) (hn : MeasurableSet n) :
    f (m ∪ n) = f m + f (n \ m) := by
  have := h.on
  rw [← union_sdiff_left, h.sdiff (hm.union hn) hm,
    inter_eq_self_of_subset_right subset_union_left]
  exact Arr.ext (by wt) (by wt) fun x => by rwₒ [add_apply, sub_apply, add_sub_cancel]

theorem union_disjoint (hm : MeasurableSet m) (hn : MeasurableSet n) (hd : Disjoint m n) :
    f (m ∪ n) = f m + f n := by
  rw [h.union hm hn, hd.symm.sdiff_eq_left]

theorem im_union (hm : MeasurableSet m) (hn : MeasurableSet n) :
    (f (m ∪ n)).im = (f m).im ⊔ (f n).im := by
  refine le_antisymm ?_ (sup_le (h.im_mono hm (hm.union hn) subset_union_left)
    (h.im_mono hn (hm.union hn) subset_union_right))
  rw [h.union hm hn]
  exact (im_add_le ..).trans (sup_le_sup_left (h.im_mono (hn.diff hm) hn sdiff_subset) _)

theorem ker_inter (hm : MeasurableSet m) (hn : MeasurableSet n) :
    (f (m ∩ n)).ker = (f m).ker ⊔ (f n).ker := by
  rw [← h.im_compl (hm.inter hn), compl_inter,
    h.im_union hm.compl hn.compl, h.im_compl hm, h.im_compl hn]


theorem sub (hm : MeasurableSet m) (hn : MeasurableSet n) :
    f m - f n = f (m \ n) - f (n \ m) := by
  have := h.on
  rw [h.sdiff hm hn, h.sdiff hn hm, inter_comm]
  exact Arr.ext (by wt) (by wt) fun x => by
    rwₒ [sub_apply, sub_apply, sub_apply, sub_apply, sub_sub_sub_cancel_right]

theorem sub_sq (hm : MeasurableSet m) (hn : MeasurableSet n) :
    ((f m - f n) ⊚ (f m - f n)) = f (m ∆ n) := by
  have := h.on
  rw [show m ∆ n = (m \ n ∪ n \ m) from rfl,
    h.union_disjoint (hm.diff hn) (hn.diff hm) disjoint_sdiff_sdiff,
    h.sdiff hm hn, h.sdiff hn hm, h.inter hm hn, h.inter hn hm]
  exact Arr.ext (by wt) (by wt) fun x => by
    rwₒ [comp_apply, sub_apply, sub_apply, map_sub, map_sub, (h.proj hm).apply_apply,
      (h.proj hn).apply_apply, add_apply, sub_apply, sub_apply, comp_apply, comp_apply]
    abel

theorem im_sub (hm : MeasurableSet m) (hn : MeasurableSet n) :
    (f m - f n).im = (f (m ∆ n)).im := by
  apply le_antisymm
  · rw [h.sub hm hn, show m ∆ n = (m \ n ∪ n \ m) from rfl, h.im_union (hm.diff hn) (hn.diff hm)]
    exact im_sub_le ..
  · rw [← h.sub_sq hm hn]
    exact im_comp_le_im ..


end Masks

namespace PhaseRF

variable {W : Coh} {P : GoodSet} {G : QGroup} {F : PhaseRF W P G}

attribute [wt] src_proj tgt_proj

namespace Base
open OAI.NumberTheory.HeckeWeil.AR

variable (hF : F.Base) (B : Box) (w : ℝ)
include hF

theorem masks : Masks (W.η.ob (F.fam.S B w)) (F.proj B w) where
  on := F.proj_on B w
  univ := hF.proj_univ B w
  compl := hF.proj_compl B w
  inter := hF.proj_inter B w

theorem rk_slot : (W.η.ob (F.fam.S B w)).rk = F.fam.ρ * B.mass := by
  rw [← Ob.len_id, ← hF.proj_univ B w, hF.len_proj B w .univ,
    show B.profile.piece univ = (B.profile : Profile G) by
      ext; rw [Profile.piece_apply _ .univ, indicator_of_mem (mem_univ _)],
    Intensity.m_profile]

variable {m n : Set (Z G)}

theorem len_ker_proj (hm : MeasurableSet m) :
    len (F.proj B w m).ker =
      F.fam.ρ * (B.mass - F.intensity.m (B.profile.piece m)) := by
  rw [mul_sub, ← hF.rk_slot B w, ← hF.len_proj B w hm, ← F.src_proj B w m,
    ← Arr.len_add_ker, add_sub_cancel_left]

theorem len_sub_proj (hm : MeasurableSet m) (hn : MeasurableSet n) :
    len (F.proj B w m - F.proj B w n) =
      F.fam.ρ * F.intensity.m (B.profile.piece (m ∆ n)) :=
  (congrArg len ((hF.masks B w).im_sub hm hn)).trans
    (hF.len_proj B w (hm.symmDiff hn))


theorem proj_strip :
    F.proj B w B.strip = (W.η.ob (F.fam.S B w)).id := by
  have hp : B.profile.piece B.strip = (B.profile : Profile G) := by
    ext z
    rw [Profile.piece_apply _ B.measurableSet_strip]
    by_cases hz : z ∈ B.strip
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, B.profile_of_notMem hz]
  have hep : (F.proj B w B.strip).Epi := epi_of_le <| by
    rw [tgt_proj, hF.rk_slot, hF.len_proj B w B.measurableSet_strip, hp, Intensity.m_profile]
  apply (hep.cancel_iff (by wt) (by wt)).mp
  rwₒ [id_comp, ((hF.masks B w).proj B.measurableSet_strip).idem]

theorem proj_strip_inter (hm : MeasurableSet m) :
    F.proj B w (B.strip ∩ m) = F.proj B w m := by
  rwₒ [hF.proj_inter B w B.measurableSet_strip hm, hF.proj_strip B w, id_comp]

theorem proj_congr (hm : MeasurableSet m) (hn : MeasurableSet n)
    (h : ∀ z ∈ B.strip, z ∈ m ↔ z ∈ n) :
    F.proj B w m = F.proj B w n := by
  have : B.strip ∩ m = B.strip ∩ n := by
    ext z; exact and_congr_right (h z)
  rw [← hF.proj_strip_inter B w hm, ← hF.proj_strip_inter B w hn, this]

end Base
end PhaseRF
end OAI.NumberTheory.BSD.RADCOM
