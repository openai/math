module
public import OAI.NumberTheory.BSD.RADCOM.Cat.SubMap
public import OAI.NumberTheory.BSD.RADCOM.Cat.Box
public import OAI.NumberTheory.BSD.RADCOM.Tactic.Wt

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet}

attribute [wt] Arr.on_iff Arr.par_iff

namespace Arr

attribute [wt] src_comp tgt_comp
  src_neg tgt_neg src_add tgt_add src_sub tgt_sub
  src_pair tgt_pair src_copair tgt_copair src_plus tgt_plus
  src_into tgt_into src_outOf tgt_outOf src_inv tgt_inv
  src_subMap tgt_subMap src_quotMap tgt_quotMap

@[wt] theorem src_pick (X Y : C.Ob) (P : C.Arr → Prop) :
    (pick X Y P).src = X := (pick_on ..).src

@[wt] theorem tgt_pick (X Y : C.Ob) (P : C.Arr → Prop) :
    (pick X Y P).tgt = Y := (pick_on ..).tgt

attribute [wt] map_le_full comap_le_full ker_le_full im_le_full graph_le_full
attribute [wt] apply_mem

-- Keep Iso opaque, synthesize Mono/Epi from Iso as low-priority fallback.
attribute [wt 100] Iso.mono Iso.epi
attribute [wt] Mono.comp Epi.comp Iso.comp Iso.inv
  Mono.plus Epi.plus Iso.plus

end Arr

namespace Ob

attribute [wt] src_id tgt_id src_zero tgt_zero
  src_fst tgt_fst src_snd tgt_snd src_inl tgt_inl src_inr tgt_inr
  src_ofGraph tgt_ofGraph
  src_incl tgt_incl src_proj tgt_proj src_cls tgt_cls
attribute [wt] box_le_full zip_mem
attribute [wt] iso_id mono_incl epi_proj epi_cls mono_inl mono_inr epi_fst epi_snd

end Ob

namespace Cut

-- Not mem_inf: if x ∈ U ⊓ V local, we want chaining to retain U ⊓ V first.
attribute [wt] zero_mem add_mem neg_mem sub_mem

@[wt] theorem wt_bot_le (U : C.Cut) : (⊥ : C.Cut) ≤ U := bot_le

@[wt_comp] theorem wt_mem {U V : C.Cut} {x : C.El} (hx : x ∈ U) (h : U ≤ V) :
    x ∈ V := h hx

end Cut

end OAI.NumberTheory.BSD.RADCOM.Sheet
