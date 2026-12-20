module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Sharp
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Interval

/-!
# Sharp passes through saturated squares
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr Ob OAI.NumberTheory.HeckeWeil.AR

set_option linter.unusedSectionVars false

variable {W : Coh} [W.Strict] {v w : W.Place}
  {A B C D : W.C.Ob} {f g i j : W.C.Arr} {d lo hi lo' hi' : ℝ}


theorem mono_redArr_of_sat (v : W.Place) (d) (t : f.tgt = B) (m : f.Mono)
    (s : W.Saturated B f.im) : (v.redArr d f).Mono := by
  have ex : ShortExact f (B.proj f.im) :=
    ⟨⟨by wt, (Ob.ker_proj s.le).symm⟩, m, by wt⟩
  exact (v.shortExact_redArr d ex (by rw [Ob.tgt_proj]; exact s.bundle)).mono

namespace Sharp

variable (hf : v.Sharp A B f lo hi)
include hf

/-- Sharp passes to a quotient. -/
theorem of_square_epi (hg : W.Isogeny C D g)
    (ti : i :ₒ A ⟶ C) (tj : j :ₒ B ⟶ D) (ei : i.Epi) (ej : j.Epi)
    (sq : g ⊚ i = j ⊚ f) :
    v.Sharp C D g lo hi := by
  have img : g.im = j.map f.im := by rwₒ [← im_comp, ← sq, ei.im_comp]
  refine ⟨hg, hf.nonneg, hf.le, ?_, ?_⟩ <;>
    rw [img, ← v.map_power_of_epi _ tj ej]
  · exact j.map_mono hf.lower
  · exact j.map_mono hf.upper

/-- Sharp passes to a saturated subbundle. -/
theorem of_square_sat_mono (hg : W.Isogeny C D g)
    (ti : i :ₒ C ⟶ A) (tj : j :ₒ D ⟶ B) (mj : j.Mono)
    (si : W.Saturated A i.im) (sj : W.Saturated B j.im)
    (sq : j ⊚ g = f ⊚ i) :
    v.Sharp C D g lo hi := by
  refine ⟨hg, hf.nonneg, hf.le, ?_, ?_⟩
  · rw [← v.redArr_zero_iff lo hg.on]
    apply (v.mono_redArr_of_sat lo tj.tgt mj sj).cancel (by wt) (by wt)
    rwₒ [← v.redArr_comp, sq, v.redArr_comp, hf.redArr_zero hf.nonneg le_rfl,
      zero_comp, comp_zero, (v.redArr_on lo ti).src, (v.redArr_on lo tj).tgt]
  · have pb : f.comap j.im = i.im := by
      apply (sj.comap hf.on).eq_of_eta si
      rwₒ [W.η.cut_comapT, W.η.cut_imT, W.η.cut_imT,
        ← hg.generic.epi.im_comp (g := W.η.arr j), ← W.η.arr_compT, sq,
        W.η.arr_compT, im_comp, hf.generic.mono.comap_map]
    rwₒ [← mj.map_le_map_iff, ← im_comp, sq, im_comp, ← pb, map_comap]
    exact le_inf ((v.map_power_le _ tj).trans hf.upper) (map_le_im ..)

theorem comp_iso (on : g :ₒ C ⟶ A) (h : g.Iso) : v.Sharp C B (f ⊚ g) lo hi := by
  have c : W.Bundle C := hf.source.of_mono on h.mono
  simpa only [zero_add] using hf.comp (of_iso v on c h)

theorem iso_comp (on : g :ₒ B ⟶ C) (h : g.Iso) : v.Sharp A C (g ⊚ f) lo hi := by
  simpa only [add_zero] using (of_iso v on hf.target h).comp hf

theorem of_square_iso (hg : g :ₒ C ⟶ D)
    (ti : i :ₒ A ⟶ C) (tj : j :ₒ B ⟶ D) (mi : i.Iso) (mj : j.Iso)
    (sq : g ⊚ i = j ⊚ f) :
    v.Sharp C D g lo hi := by
  have e : g = (j ⊚ f) ⊚ i.inv := by rwₒ [← sq, comp_assoc, mi.comp_inv, comp_id]
  rw [e]
  exact (hf.iso_comp tj mj).comp_iso (by wt) mi.inv

theorem preMap {X Y} (hx : W.Reg A X) (e : (W.η.arr f).map X = Y) :
    v.Sharp (W.pre A X) (W.pre B Y) (W.preMap f X Y) lo hi := by
  have hy : W.Reg B Y := e ▸ hf.reg_map hx
  exact hf.of_square_sat_mono (hf.toIsogeny.preMap hx e)
    (by wt) (by wt) (by wt) hx.saturated_inc hy.saturated_inc
    (W.inc_preMap hf.on hx hy e.le)

theorem postMap {X Y} (hx : W.Reg A X) (e : (W.η.arr f).map X = Y) :
    v.Sharp (W.post A X) (W.post B Y) (W.postMap f X Y) lo hi := by
  have hy : W.Reg B Y := e ▸ hf.reg_map hx
  exact hf.of_square_epi (hf.toIsogeny.postMap hx e)
    (by wt) (by wt) (by wt) (by wt) (W.postMap_proj hf.on hx hy e.le)

end Sharp

theorem IsSharp.preMap (hf : v.IsSharp A B f) {X Y} (hx : W.Reg A X)
    (e : (W.η.arr f).map X = Y) :
    v.IsSharp (W.pre A X) (W.pre B Y) (W.preMap f X Y) := by
  obtain ⟨_,_,h⟩ := hf
  exact (h.preMap hx e).isSharp

theorem IsSharp.postMap (hf : v.IsSharp A B f) {X Y} (hx : W.Reg A X)
    (e : (W.η.arr f).map X = Y) :
    v.IsSharp (W.post A X) (W.post B Y) (W.postMap f X Y) := by
  obtain ⟨_,_,h⟩ := hf
  exact (h.postMap hx e).isSharp

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
