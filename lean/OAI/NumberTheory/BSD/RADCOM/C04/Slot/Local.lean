module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.SharpDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Red
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Defect
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus

/-!
# Local isomorphisms and local epimorphisms

Detected on reductions, imply corresponding generic property.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place

open Sheet OAI.NumberTheory.HeckeWeil.AR Arr Ob

set_option linter.unusedSectionVars false

variable {W : Coh} [W.Strict] {v : W.Place}
  {A B : W.C.Ob} {f g i j : W.C.Arr} {d : ℝ}

theorem LocalIso.localEpi (hf : v.LocalIso f) : v.LocalEpi f :=
  fun d hd ↦ (hf d hd).epi

theorem LocalIso.of_iso (v : W.Place) (i : f.Iso) : v.LocalIso f :=
  fun d _ ↦ v.iso_redArr d i

theorem LocalIso.comp (hg : v.LocalIso g) (hf : v.LocalIso f) (mid : f.tgt = g.src) :
    v.LocalIso (g ⊚ f) := by
  intro d hd
  rw [v.redArr_comp d mid]
  exact (hg d hd).comp (hf d hd) (by wt)

theorem LocalIso.mul (hf : v.LocalIso f) (hg : v.LocalIso g) : v.LocalIso (f * g) := by
  intro d hd
  rw [← v.redArr_mul_redArr]
  exact (hf d hd).mul (hg d hd)

theorem LocalIso.of_square (hf : v.LocalIso f) (hi : v.LocalIso i) (hj : v.LocalIso j)
    (m₁ : g.tgt = j.src) (m₂ : i.tgt = f.src) (sq : j ⊚ g = f ⊚ i) :
    v.LocalIso g := by
  intro d hd
  have := ((hj d hd).inv).comp
    ((hf d hd).comp ((hi d hd)) (by wt))
    (by rwₒ [← v.redArr_comp, ← sq]; wt)
  rwₒ [← v.redArr_comp, ← sq, v.redArr_comp, ← comp_assoc, (hj d hd).inv_comp,
    id_comp] at this
  exact this

theorem LocalIso.plus (hf : v.LocalIso f) (hg : v.LocalIso g) : v.LocalIso (f ⊞ g) := by
  intro d hd
  have sq := mulPlus_nat (v.tape d).id f g
  have hj := iso_mulPlus (v.tape d).id.tgt f.tgt g.tgt
  unfold LocalIso redArr at *
  rwₒ [← id_comp (f := (v.tape d).id * (f ⊞ g)) (X := (mulPlus _ _ _).src), ← hj.inv_comp,
    comp_assoc, sq]
  exact hj.inv.comp (((hf d hd).plus (hg d hd)).comp (by wt) (by wt)) (by wt)


theorem LocalEpi.of_epi (v : W.Place) (i : f.Epi) : v.LocalEpi f :=
  fun d _ ↦ v.epi_redArr d i

theorem LocalEpi.comp (hg : v.LocalEpi g) (hf : v.LocalEpi f) (mid : f.tgt = g.src) :
    v.LocalEpi (g ⊚ f) := by
  intro d hd
  rw [v.redArr_comp d mid]
  exact (hg d hd).comp (hf d hd) (by wt)

theorem LocalEpi.mul (hf : v.LocalEpi f) (hg : v.LocalEpi g) : v.LocalEpi (f * g) := by
  intro d hd
  rw [← v.redArr_mul_redArr]
  exact (hf d hd).mul (hg d hd)

theorem LocalEpi.of_square (hf : v.LocalEpi f) (hi : v.LocalIso i) (hj : v.LocalIso j)
    (m₁ : g.tgt = j.src) (m₂ : i.tgt = f.src) (sq : j ⊚ g = f ⊚ i) :
    v.LocalEpi g := by
  intro d hd
  have := ((hj d hd).inv.epi).comp
    ((hf d hd).comp ((hi d hd).epi) (by wt))
    (by rwₒ [← v.redArr_comp, ← sq]; wt)
  rwₒ [← v.redArr_comp, ← sq, v.redArr_comp, ← comp_assoc, (hj d hd).inv_comp,
    id_comp] at this
  exact this

theorem LocalEpi.plus (hf : v.LocalEpi f) (hg : v.LocalEpi g) : v.LocalEpi (f ⊞ g) := by
  intro d hd
  have sq := mulPlus_nat (v.tape d).id f g
  have hj := iso_mulPlus (v.tape d).id.tgt f.tgt g.tgt
  unfold LocalEpi redArr at *
  rwₒ [← id_comp (f := (v.tape d).id * (f ⊞ g)) (X := (mulPlus _ _ _).src), ← hj.inv_comp,
    comp_assoc, sq]
  exact hj.inv.epi.comp (((hf d hd).plus (hg d hd)).comp (by wt) (by wt)) (by wt)

theorem LocalEpi.of_comp (h : v.LocalEpi (g ⊚ f)) (mid : f.tgt = g.src) :
    v.LocalEpi g :=
  fun d hd ↦ Epi.of_comp (v.redArr_comp d mid ▸ h d hd)

/-! ## Detecting generic isomorphisms -/

theorem epi_generic_of_red (hd : 0 < d)
    (t : f.tgt = B) (b : W.Bundle B) (hf : (v.redArr d f).Epi) :
    (W.η.arr f).Epi := by
  apply epi_of_le
  rw [W.η.tgt_arr, t]
  apply le_of_mul_le_mul_left _ (mul_pos v.pos hd)
  have := v.defect_nonneg hd.le t b
  rw [defect, sub_nonneg, hf.im, tgt_redArr, t, charge_full, v.d_red hd.le b] at this
  exact this

theorem LocalEpi.generic (hf : v.LocalEpi f) (t : f.tgt = B) (b : W.Bundle B) :
    (W.η.arr f).Epi :=
  epi_generic_of_red zero_lt_one t b (hf 1 zero_le_one)

theorem LocalEpi.defect_zero (hf : v.LocalEpi f) (t : f.tgt = B) (b : W.Bundle B) (hd : 0 ≤ d) :
    v.defect d f = 0 :=
  (v.defect_zero_epi hd t b (hf.generic t b)).mpr (hf d hd)

section

variable (on : f :ₒ A ⟶ B) (a : W.Bundle A) (b : W.Bundle B)
include on a b

theorem mono_generic_of_red (hd : 0 < d) (hf : (v.redArr d f).Mono) :
    (W.η.arr f).Mono := by
  apply mono_of_le
  rw [W.η.src_arr, on.src]
  apply le_of_mul_le_mul_left _ (mul_pos v.pos hd)
  have := v.defect_nonneg hd.le on.tgt b
  rw [defect, sub_nonneg, W.d_im (v.redArr_on d on).src hf, v.d_red hd.le a] at this
  exact this

theorem LocalIso.generic (hf : v.LocalIso f) : (W.η.arr f).Iso :=
  ⟨mono_generic_of_red on a b zero_lt_one (hf 1 zero_le_one).mono,
    hf.localEpi.generic on.tgt b⟩

theorem LocalIso.isogeny (hf : v.LocalIso f) : W.Isogeny A B f :=
  ⟨a,b,on,hf.generic on a b⟩

theorem LocalEpi.localIso (hf : v.LocalEpi f) (rk : W.r A ≤ W.r B) : v.LocalIso f := by
  have m : (W.η.arr f).Iso := (hf.generic on.tgt b).iso_of_le (by
    rw [W.η.src_arr, on.src, W.η.tgt_arr, on.tgt]; exact rk)
  have i : W.Isogeny A B f := ⟨a,b,on,m⟩
  exact fun d hd ↦ (i.defect_zero v hd).mp (hf.defect_zero on.tgt b hd)

end

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
