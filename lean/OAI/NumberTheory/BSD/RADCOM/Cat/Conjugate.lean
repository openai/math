module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
# Invariance under isomorphisms
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Arr

variable {C : Sheet} {f g f' g' : C.Arr}

namespace Iso

theorem mono_comp_iff_left (hf : f.Iso) (mid : f.tgt = g.src) :
    (g ⊚ f).Mono ↔ g.Mono := by
  refine ⟨fun h => ?_, fun h => h.comp hf.mono mid⟩
  have t := h.comp hf.inv.mono (by wt)
  rwₒ [comp_assoc, hf.comp_inv, comp_id] at t
  exact t

theorem mono_comp_iff_right (hg : g.Iso) (mid : f.tgt = g.src) :
    (g ⊚ f).Mono ↔ f.Mono :=
  ⟨Mono.of_comp, fun h => hg.mono.comp h mid⟩

theorem epi_comp_iff_left (hf : f.Iso) (mid : f.tgt = g.src) :
    (g ⊚ f).Epi ↔ g.Epi :=
  ⟨Epi.of_comp, fun h => h.comp hf.epi mid⟩

theorem epi_comp_iff_right (hg : g.Iso) (mid : f.tgt = g.src) :
    (g ⊚ f).Epi ↔ f.Epi := by
  refine ⟨fun h => ?_, fun h => hg.epi.comp h mid⟩
  have t := hg.inv.epi.comp h (by wt)
  rwₒ [← comp_assoc, hg.inv_comp, id_comp] at t
  exact t

theorem iso_comp_iff_left (hf : f.Iso) (mid : f.tgt = g.src) :
    (g ⊚ f).Iso ↔ g.Iso :=
  and_congr (hf.mono_comp_iff_left mid) (hf.epi_comp_iff_left mid)

theorem iso_comp_iff_right (hg : g.Iso) (mid : f.tgt = g.src) :
    (g ⊚ f).Iso ↔ f.Iso :=
  and_congr (hg.mono_comp_iff_right mid) (hg.epi_comp_iff_right mid)

end Iso

/-- A square presenting f and f' as conjugate via isomorphisms a and b.
Use `h.mono_iff`, etc. -/
structure Conj (a b f f' : C.Arr) : Prop where
  on : f :ₒ a.src ⟶ b.src
  on' : f' :ₒ a.tgt ⟶ b.tgt
  leftIso : a.Iso
  rightIso : b.Iso
  eq : b ⊚ f = f' ⊚ a

attribute [wt_fwd] Conj.on Conj.on' Conj.leftIso Conj.rightIso

namespace Conj
variable {a b c : C.Arr}

theorem of_eq (e : b ⊚ f = f' ⊚ a) (ht : f.tgt = b.src) (hs : a.tgt = f'.src)
    (ha : a.Iso) (hb : b.Iso) : Conj a b f f' :=
  ⟨⟨by simpa using congrArg src e, ht⟩, ⟨hs.symm, by simpa using congrArg tgt e.symm⟩, ha, hb, e⟩

theorem symm (h : Conj a b f f') : Conj a.inv b.inv f' f := by
  refine ⟨by wt, by wt, h.leftIso.inv, h.rightIso.inv, ?_⟩
  apply h.leftIso.epi.cancel (by wt) (by wt)
  rwₒ [comp_assoc, ← h.eq, ← comp_assoc, h.rightIso.inv_comp, id_comp,
    comp_assoc, h.leftIso.inv_comp, comp_id]

theorem mono_iff (h : Conj a b f f') : f.Mono ↔ f'.Mono := by
  rwₒ [← h.rightIso.mono_comp_iff_right, h.eq, h.leftIso.mono_comp_iff_left]

theorem epi_iff (h : Conj a b f f') : f.Epi ↔ f'.Epi := by
  rwₒ [← h.rightIso.epi_comp_iff_right, h.eq, h.leftIso.epi_comp_iff_left]

theorem iso_iff (h : Conj a b f f') : f.Iso ↔ f'.Iso := and_congr h.mono_iff h.epi_iff

theorem im (h : Conj a b f f') : b.map f.im = f'.im := by
  rwₒ [← im_comp, h.eq, h.leftIso.epi.im_comp]

theorem ker (h : Conj a b f f') : a.map f.ker = f'.ker := by
  rwₒ [← h.rightIso.mono.ker_comp, h.eq, ker_comp, h.leftIso.epi.map_comap]

theorem exact_iff (h : Conj a b f f') (k : Conj b c g g') :
    Exact f g ↔ Exact f' g' := by
  have lem : f.im = g.ker ↔ f'.im = g'.ker := by
    rwₒ [← h.im, ← k.ker, h.rightIso.mono.map_inj]
  exact ⟨fun e => ⟨by wt, lem.mp e.eq⟩, fun e => ⟨by wt, lem.mpr e.eq⟩⟩

theorem shortExact_iff (h : Conj a b f f') (k : Conj b c g g') :
    ShortExact f g ↔ ShortExact f' g' :=
  ⟨fun e => ⟨(h.exact_iff k).mp e.toExact, h.mono_iff.mp e.mono, k.epi_iff.mp e.epi⟩,
    fun e => ⟨(h.exact_iff k).mpr e.toExact, h.mono_iff.mpr e.mono, k.epi_iff.mpr e.epi⟩⟩

end Conj
end OAI.NumberTheory.BSD.RADCOM.Sheet.Arr
