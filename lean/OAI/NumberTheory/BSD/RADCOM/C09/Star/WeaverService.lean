module

public import OAI.NumberTheory.BSD.RADCOM.C09.Star.MaskService
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.BaseService

/-! # Combining volume with masks -/

namespace OAI.NumberTheory.BSD.RADCOM.C09.Weaver

theorem copy_masked {W : Coh} [W.Strict] {G : QGroup}
    (L : Weaver W G) [L.Masked] (z) : Masked {L with second := z} where
  clear_mask := L.clear_mask
  mask_anti := L.mask_anti
  len_mask := L.len_mask
  pressure d w _ _ _ _ c _ hp _ hx _ hm _ _ hd _ hc :=
    L.pressure d w ⟨c.color, c.width⟩ hp hx hm hd hc

public theorem service [MaskService] [BaseService] : Service where
  exists_link hG R _ _ _ ha hb := by
    obtain ⟨L, base, hn, hr, hm⟩ := MaskService.masks hG R ha hb
    obtain ⟨z, S, k, b⟩ := BaseService.base hG R ha hb L base hn hr
    exact ⟨_, S, k, copy_masked L z, b⟩

end OAI.NumberTheory.BSD.RADCOM.C09.Weaver
