module
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import OAI.NumberTheory.BSD.RADCOM.Cat.ArrSub

/-!
# Local length and composition of arrows

Inner estimates; congruence of parallel arrows modulo a local length.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.LocLen

variable {C : Sheet} (ℓ : C.LocLen) {f g h k : C.Arr}

theorem arr_nonneg (hf : ℓ.Local f.im) : 0 ≤ ℓ.arr f := ℓ.nonneg hf

theorem arr_comp_le_left (hf : ℓ.Local f.im) (g) :
    ℓ.arr (f ⊚ g) ≤ ℓ.arr f := by
  rw [arr, Arr.im_comp]
  exact ℓ.mono hf (Arr.map_le_im ..)

theorem arr_comp_le_right (f) (hg : ℓ.Local g.im) :
    ℓ.arr (f ⊚ g) ≤ ℓ.arr g := by
  rw [arr, Arr.im_comp]
  exact ℓ.map_le f hg

theorem arr_comp_ker {f g : C.Arr} (hm : g.tgt = f.src)
    (hg : ℓ.Local g.im) :
    ℓ.arr (f ⊚ g) + ℓ (g.im ⊓ f.ker) = ℓ.arr g := by
  rw [arr, Arr.im_comp]
  exact ℓ.map f hg (by rw [← hm]; exact g.im_le_full)

theorem arr_comp_lower (hm : g.tgt = f.src) (hl : ℓ.Local f.src.full) :
    ℓ.arr f + ℓ.arr g - ℓ.obj f.src ≤ ℓ.arr (f ⊚ g) := by
  have e := ℓ.ker_add_im f hl
  change ℓ f.ker + ℓ.arr f = ℓ.obj f.src at e
  have hg := (show ℓ.Local g.tgt.full from hm.symm ▸ hl).of_le g.im_le_full
  rw [← e, ← ℓ.arr_comp_ker hm hg]
  rw [sub_le_iff_le_add, ← add_assoc, add_comm (ℓ.arr f), add_assoc, add_comm (ℓ f.ker)]
  exact add_le_add le_rfl (add_le_add le_rfl (ℓ.mono hl.ker inf_le_right))

theorem arr_comp_eq_left (hm : g.tgt = f.src) (hl : ℓ.Local f.src.full)
    (hg : ℓ.arr g = ℓ.obj g.tgt) :
    ℓ.arr (f ⊚ g) = ℓ.arr f := by
  refine le_antisymm (ℓ.arr_comp_le_left hl.im _) ?_
  simpa [hg, hm] using ℓ.arr_comp_lower hm hl

theorem arr_comp_eq_right (hm : g.tgt = f.src) (hl : ℓ.Local f.src.full)
    (hf : ℓ.arr f = ℓ.obj f.src) :
    ℓ.arr (f ⊚ g) = ℓ.arr g := by
  refine le_antisymm (ℓ.arr_comp_le_right _ (hl.of_le (by rw [← hm]; exact g.im_le_full))) ?_
  simpa [hf] using ℓ.arr_comp_lower hm hl

theorem arr_comp_epi (hm : g.tgt = f.src) (hg : g.Epi) : ℓ.arr (f ⊚ g) = ℓ.arr f := by
  rw [arr, Arr.im_comp, hg, hm]
  rfl

theorem arr_mono_comp (hm : g.tgt = f.src) (hf : f.Mono) (hg : ℓ.Local g.im) :
    ℓ.arr (f ⊚ g) = ℓ.arr g := by
  simpa [show f.ker = ⊥ from hf, ℓ.zero] using ℓ.arr_comp_ker hm hg

theorem sup_le_sum {U V : C.Cut} (hu : ℓ.Local U) (hv : ℓ.Local V) :
    ℓ (U ⊔ V) ≤ ℓ U + ℓ V := by
  simpa using ℓ.gap_sup_le hu hv ⊥ ⊥

theorem arr_add_le (hf : ℓ.Local f.im) (hg : ℓ.Local g.im) :
    ℓ.arr (f + g) ≤ ℓ.arr f + ℓ.arr g :=
  (ℓ.mono (hf.sup hg) (f.im_add_le g)).trans (ℓ.sup_le_sum hf hg)

theorem arr_sub_le (hf : ℓ.Local f.im) (hg : ℓ.Local g.im) :
    ℓ.arr (f - g) ≤ ℓ.arr f + ℓ.arr g :=
  (ℓ.mono (hf.sup hg) (f.im_sub_le g)).trans (ℓ.sup_le_sum hf hg)

theorem arr_neg (f : C.Arr) : ℓ.arr (-f) = ℓ.arr f := by rw [arr, Arr.im_neg, arr]

namespace Local
variable {ℓ}

theorem of_tgt (ht : ℓ.Local f.tgt.full) : ℓ.Local f.im :=
  ht.of_le f.im_le_full

theorem comp_left (f : C.Arr) (hg : ℓ.Local g.im) : ℓ.Local (f ⊚ g).im := by
  rw [Arr.im_comp]
  exact hg.map _

theorem comp_right (hf : ℓ.Local f.im) (g) : ℓ.Local (f ⊚ g).im := by
  rw [Arr.im_comp]
  exact hf.of_le (Arr.map_le_im ..)

theorem add (hf : ℓ.Local f.im) (hg : ℓ.Local g.im) : ℓ.Local (f + g).im :=
  (hf.sup hg).of_le (f.im_add_le g)

theorem neg (hf : ℓ.Local f.im) : ℓ.Local (-f).im := by
  rw [Arr.im_neg]
  exact hf

end Local

/-- Local image of length zero. -/
structure ArrNull (f : C.Arr) : Prop where
  im : ℓ.Local f.im
  eq_zero : ℓ.arr f = 0

/-- Congruent modulo arrows with local image of length zero. -/
structure Congr (f g : C.Arr) : Prop where
  par : f.Par g
  null : ℓ.ArrNull (f - g)

namespace ArrNull

theorem of_le (hf : ℓ.Local f.im) (h : ℓ.arr f ≤ 0) : ℓ.ArrNull f :=
  ⟨hf, le_antisymm h (ℓ.arr_nonneg hf)⟩

theorem zero (X Y : C.Ob) : ℓ.ArrNull (X.zero Y) := by
  constructor
  · simp
  · simp [arr, ℓ.zero]

variable {ℓ}

theorem neg (hf : ℓ.ArrNull f) : ℓ.ArrNull (-f) :=
  ⟨hf.im.neg, by rw [ℓ.arr_neg, hf.eq_zero]⟩

theorem add (hf : ℓ.ArrNull f) (hg : ℓ.ArrNull g) : ℓ.ArrNull (f + g) := by
  apply of_le _ (hf.im.add hg.im)
  simpa [hf.eq_zero,hg.eq_zero] using ℓ.arr_add_le hf.im hg.im

theorem comp_left (f : C.Arr) (hg : ℓ.ArrNull g) : ℓ.ArrNull (f ⊚ g) :=
  of_le _ (hg.im.comp_left f) ((ℓ.arr_comp_le_right f hg.im).trans_eq hg.eq_zero)

theorem comp_right (hf : ℓ.ArrNull f) (g : C.Arr) : ℓ.ArrNull (f ⊚ g) :=
  of_le _ (hf.im.comp_right g) ((ℓ.arr_comp_le_left hf.im g).trans_eq hf.eq_zero)

theorem of_comp_epi (h : ℓ.ArrNull (f ⊚ g)) (hm : g.tgt = f.src) (hg : g.Epi) :
    ℓ.ArrNull f := by
  obtain ⟨a,b⟩ := h
  rw [ℓ.arr_comp_epi hm hg] at b
  rw [Arr.im_comp, hg, hm] at a
  exact ⟨a,b⟩

theorem of_mono_comp (h : ℓ.ArrNull (f ⊚ g)) (hm : g.tgt = f.src) (hf : f.Mono) :
    ℓ.ArrNull g := by
  obtain ⟨a,b⟩ := h
  rw [Arr.im_comp, ℓ.local_map_iff hf (by rw [← hm]; exact g.im_le_full)] at a
  rw [ℓ.arr_mono_comp hm hf a] at b
  exact ⟨a,b⟩

end ArrNull

namespace Congr

@[refl] theorem refl (f) : ℓ.Congr f f :=
  ⟨.refl _, by rw [Arr.sub_self_zero]; exact .zero ..⟩

variable {ℓ}

theorem of_len (par : f.Par g) (hl : ℓ.Local f.src.full) (h : ℓ.arr (f - g) = 0) :
    ℓ.Congr f g := by
  have h' : ℓ.Local (f-g).src.full := hl
  exact ⟨par,h'.im,h⟩

theorem len (h : ℓ.Congr f g) : ℓ.arr (f - g) = 0 := h.null.eq_zero

@[symm] theorem symm (h : ℓ.Congr f g) : ℓ.Congr g f :=
  ⟨h.par.symm, by rw [← Arr.sub_negate h.par]; exact h.null.neg⟩

theorem trans (h₁ : ℓ.Congr f g) (h₂ : ℓ.Congr g k) : ℓ.Congr f k :=
  ⟨h₁.par.trans h₂.par, by rw [← Arr.sub_chain h₁.par h₂.par]; exact h₁.null.add h₂.null⟩

instance : Trans ℓ.Congr ℓ.Congr ℓ.Congr := ⟨trans⟩

theorem comp_left (h : ℓ.Congr f g) (k) : ℓ.Congr (k ⊚ f) (k ⊚ g) :=
  ⟨⟨h.par.1,rfl⟩, by rw [← Arr.comp_sub k h.par]; exact h.null.comp_left k⟩

theorem comp_right (h : ℓ.Congr f g) (k) : ℓ.Congr (f ⊚ k) (g ⊚ k) :=
  ⟨⟨rfl,h.par.2⟩, by rw [← Arr.sub_comp h.par]; exact h.null.comp_right k⟩

theorem comp (a : ℓ.Congr f g) (b : ℓ.Congr h k) : ℓ.Congr (f ⊚ h) (g ⊚ k) :=
  (a.comp_right h).trans (b.comp_left g)

theorem of_comp_epi (h : ℓ.Congr (f ⊚ k) (g ⊚ k)) (p : f.Par g)
    (hm : k.tgt = f.src) (hk : k.Epi) : ℓ.Congr f g :=
  ⟨p, ArrNull.of_comp_epi (by rw [Arr.sub_comp p]; exact h.null) hm hk⟩

theorem of_mono_comp (h : ℓ.Congr (k ⊚ f) (k ⊚ g)) (p : f.Par g)
    (hm : f.tgt = k.src) (hk : k.Mono) : ℓ.Congr f g :=
  ⟨p, ArrNull.of_mono_comp (by rw [Arr.comp_sub k p]; exact h.null) hm hk⟩

theorem add (a : ℓ.Congr f g) (b : ℓ.Congr h k) (p : f.Par h) : ℓ.Congr (f+h) (g+k) :=
  ⟨⟨a.par.1,a.par.2⟩, by rw [Arr.sub_sum_par a.par b.par p]; exact a.null.add b.null⟩

theorem neg (a : ℓ.Congr f g) : ℓ.Congr (-f) (-g) :=
  ⟨⟨a.par.1,a.par.2⟩, by rw [Arr.neg_pair_sub a.par]; exact a.symm.null⟩

theorem sub (a : ℓ.Congr f g) (b : ℓ.Congr h k) (p : f.Par h) : ℓ.Congr (f-h) (g-k) :=
  a.add b.neg ⟨p.1,p.2⟩

theorem local_of (a : ℓ.Congr f g) (hg : ℓ.Local g.im) : ℓ.Local f.im := by
  rw [← Arr.add_to_sub a.par]
  exact a.null.im.add hg

theorem arr_le (a : ℓ.Congr f g) (hg : ℓ.Local g.im) : ℓ.arr f ≤ ℓ.arr g := by
  simpa only [Arr.add_to_sub a.par, a.len, zero_add] using ℓ.arr_add_le a.null.im hg

theorem arr_eq (a : ℓ.Congr f g) (hg : ℓ.Local g.im) : ℓ.arr f = ℓ.arr g :=
  le_antisymm (a.arr_le hg) (a.symm.arr_le (a.local_of hg))

end Congr

end OAI.NumberTheory.BSD.RADCOM.Sheet.LocLen
