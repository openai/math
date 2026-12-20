module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Factor

/-! Induced maps on subobjects and quotient objects. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet}
  {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Arr
open Ob

theorem comp_map_le (hf : f.map U ≤ V) (hg : g.map V ≤ W) : (g ⊚ f).map U ≤ W := by
  rw [map_comp]; exact (g.map_mono hf).trans hg

section
variable [C.Reg]

theorem im_comp_incl (s : f.src = X) (U : C.Cut) : (f ⊚ X.incl U).im = f.map U := by
  rw [im_comp,im_incl_inf,← s,map_inf_src]

theorem incl_subMap (h : f.map U ≤ V) :
    f.tgt.incl V ⊚ f.subMap U V = f ⊚ f.src.incl U :=
  comp_into (mono_incl ..) (by simp)
    (by rw [im_comp_incl rfl,le_im_incl_iff]; exact ⟨h,map_le_full ..⟩)

theorem On.subMap (hf : f :ₒ X ⟶ Y) (U V : C.Cut) :
    f.subMap U V :ₒ X.sub U ⟶ Y.sub V := by simp [hf.src,hf.tgt]

theorem On.incl_subMap (hf : f :ₒ X ⟶ Y) (h : f.map U ≤ V) :
    Y.incl V ⊚ f.subMap U V = f ⊚ X.incl U := by
  rw [← hf.src,← hf.tgt]
  exact Arr.incl_subMap h

theorem incl_subMap_apply (h : f.map U ≤ V) (x : C.El) :
    f.tgt.incl V (f.subMap U V x) = f (f.src.incl U x) :=
  congr_apply (incl_subMap h) x

theorem subMap_eq (t : g.tgt = f.tgt.sub V)
    (sq : f.tgt.incl V ⊚ g = f ⊚ f.src.incl U) :
    f.subMap U V = g :=
  into_eq (mono_incl ..) t sq

theorem map_le_of_incl_square
    (sq : Y.incl V ⊚ g = f ⊚ f.src.incl U) : f.map U ≤ V := by
  rw [← im_comp_incl rfl, ← sq]
  exact (im_comp_le_im ..).trans ((im_incl_inf ..).le.trans inf_le_left)

theorem subMap_comp (mid : f.tgt = g.src) (hf : f.map U ≤ V) (hg : g.map V ≤ W) :
    (g ⊚ f).subMap U W = g.subMap V W ⊚ f.subMap U V := by
  apply subMap_eq (by simp)
  rw [tgt_comp,src_comp,← comp_assoc,incl_subMap hg,
      comp_assoc,← mid,incl_subMap hf,comp_assoc]

@[simp] theorem subMap_id (X : C.Ob) (U : C.Cut) : X.id.subMap U U = (X.sub U).id := by
  apply subMap_eq (by simp); simp

theorem ker_subMap (h : f.map U ≤ V) :
    (f.subMap U V).ker = (f.src.incl U).comap f.ker := by
  rw [← (mono_incl f.tgt V).ker_comp (by simp),incl_subMap h,ker_comp (by simp)]

theorem im_subMap (h : f.map U ≤ V) :
    (f.subMap U V).im = (f.tgt.incl V).comap (f.map U) := by
  rw [← im_comp_incl rfl,← incl_subMap h,im_comp]
  apply Eq.symm
  apply (mono_incl ..).comap_map
  simpa using im_le_full (f.subMap U V)

theorem Mono.subMap (m : f.Mono) (h : f.map U ≤ V) : (f.subMap U V).Mono := by
  unfold Mono
  rw [ker_subMap h, m.ker, comap_bot, (mono_incl ..).ker]

theorem epi_subMap (h : f.map U = V) : (f.subMap U V).Epi := by
  unfold Epi; rw [im_subMap h.le]
  have he : f.map U = (f.tgt.incl V).im :=
    h.trans (im_incl (h.ge.trans (map_le_full ..))).symm
  rw [he,comap_im,src_incl,tgt_subMap]

theorem Iso.subMap (i : f.Iso) (h : f.map U = V) : (f.subMap U V).Iso :=
  ⟨i.mono.subMap h.le, epi_subMap h⟩

end
section
variable [C.Coker]

theorem ker_proj_comp (t : f.tgt = Y) (V : C.Cut) :
    (Y.proj V ⊚ f).ker = f.comap V := by
  rw [ker_comp (by simp [t]),ker_proj_inf, ← t, comap_inf_tgt]

theorem quotMap_proj (h : f.map U ≤ V) :
    f.quotMap U V ⊚ f.src.proj U = f.tgt.proj V ⊚ f :=
  outOf_comp (epi_proj ..) (by simp)
    (by rw [ker_proj_comp rfl,ker_proj_inf]; exact map_le_iff_inf_le_comap.mp h)

theorem On.quotMap (hf : f :ₒ X ⟶ Y) (U V : C.Cut) :
    f.quotMap U V :ₒ X.quot U ⟶ Y.quot V := by simp [hf.src,hf.tgt]

theorem On.quotMap_proj (hf : f :ₒ X ⟶ Y) (h : f.map U ≤ V) :
    f.quotMap U V ⊚ X.proj U = Y.proj V ⊚ f := by
  rw [← hf.src,← hf.tgt]; exact Arr.quotMap_proj h

theorem quotMap_proj_apply (h : f.map U ≤ V) (x : C.El) :
    f.quotMap U V (f.src.proj U x) = f.tgt.proj V (f x) :=
  congr_apply (quotMap_proj h) x

theorem quotMap_eq (s : g.src = f.src.quot U)
    (sq : g ⊚ f.src.proj U = f.tgt.proj V ⊚ f) :
    f.quotMap U V = g :=
  outOf_eq (epi_proj ..) s.symm sq

theorem map_le_of_proj_square
    (sq : g ⊚ f.src.proj U = f.tgt.proj V ⊚ f) : f.map U ≤ V := by
  rw [map_le_iff_inf_le_comap, ← ker_proj_comp rfl, ← sq, ← ker_proj_inf]
  exact ker_le_ker_comp ..

theorem quotMap_comp (mid : f.tgt = g.src) (hf : f.map U ≤ V) (hg : g.map V ≤ W) :
    (g ⊚ f).quotMap U W = g.quotMap V W ⊚ f.quotMap U V := by
  apply quotMap_eq (by simp)
  rw [tgt_comp,src_comp, comp_assoc,quotMap_proj hf,mid,
      ← comp_assoc,quotMap_proj hg,comp_assoc]

@[simp] theorem quotMap_id (X : C.Ob) (U : C.Cut) :
    X.id.quotMap U U = (X.quot U).id := by
  apply quotMap_eq (by simp); simp

theorem im_quotMap (h : f.map U ≤ V) :
    (f.quotMap U V).im = (f.tgt.proj V).map f.im := by
  rw [← (epi_proj f.src U).im_comp (by simp),quotMap_proj h,im_comp]

theorem ker_quotMap (h : f.map U ≤ V) :
    (f.quotMap U V).ker = (f.src.proj U).map (f.comap V) := by
  rw [← ker_proj_comp rfl,← quotMap_proj h,ker_comp (by simp)]
  apply Eq.symm
  apply (epi_proj ..).map_comap
  simpa using ker_le_full (f.quotMap U V)

theorem Epi.quotMap (e : f.Epi) (h : f.map U ≤ V) : (f.quotMap U V).Epi := by
  apply Epi.of_comp (f := f.src.proj U)
  rw [quotMap_proj h]
  exact (epi_proj ..).comp e (by simp)

theorem mono_quotMap (h : f.comap V = U) : (f.quotMap U V).Mono := by
  unfold Mono
  rw [ker_quotMap, h, map_proj_self]
  rw [map_le_iff_inf_le_comap, h]; exact inf_le_left

theorem Iso.quotMap_of_comap (i : f.Iso) (h : f.comap V = U) :
    (f.quotMap U V).Iso := by
  refine ⟨mono_quotMap h, i.epi.quotMap ?_⟩
  rw [map_le_iff_inf_le_comap,h]; exact inf_le_left

theorem Iso.quotMap (i : f.Iso) (hu : U ≤ f.src.full) (h : f.map U = V) :
    (f.quotMap U V).Iso :=
  i.quotMap_of_comap (by rw [← h, i.mono.comap_map hu])

end
end Arr
end OAI.NumberTheory.BSD.RADCOM.Sheet
