module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Local
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.RedPlus

/-!
# Local surjectivity and vanishing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Coh Filter Topology

variable {W : Coh} [W.Strict] {v : W.Place} {d : ℝ} {f g k : W.C.Arr}

theorem localEpi_of_red (hd : 0 < d) (h : (v.redArr d f).Epi) : v.LocalEpi f := by
  have ex : Exact f (f.tgt.proj f.im) :=
    ⟨by wt, (Ob.ker_proj f.im_le_full).symm⟩
  have aux (x : ℝ) : (v.redArr x f).Epi ↔ v.red x (f.tgt.quot f.im) = 0 := by
    have e := f.tgt.epi_proj f.im
    have s := v.exact_redArr x ex e
    rw [Arr.Epi,s.eq,s.mid,← (v.epi_redArr x e).tgt_full_eq_bot,
      Ob.full_eq_bot,tgt_redArr,Ob.tgt_proj]
  exact fun x hx ↦ (aux x).mpr (v.red_eq_zero_of_red_eq_zero hd ((aux d).mp h) hx)

def Vanishes (v : W.Place) (d : ℝ) (f : W.C.Arr) : Prop := (v.redArr d f).im = ⊥

theorem vanishes_iff (v : W.Place) (d : ℝ) {B} (t : f.tgt = B) :
    v.Vanishes d f ↔ f.im ≤ v.power d B := by
  rw [Vanishes,v.im_redArr d t, Arr.map_eq_bot_iff (by wt),ker_reduce]

theorem Vanishes.mono (z : v.Vanishes d f) {d' : ℝ} (hd : 0 ≤ d') (l : d' ≤ d) :
    v.Vanishes d' f :=
  (v.vanishes_iff d' rfl).mpr (((v.vanishes_iff d rfl).mp z).trans (v.power_anti hd l _))

theorem vanishes_comp (v : W.Place) (d : ℝ) (mid : f.tgt = g.src) :
    v.Vanishes d (g ⊚ f) ↔ (v.redArr d f).im ≤ (v.redArr d g).ker := by
  rwₒ [Vanishes,redArr_comp,Arr.im_comp,Arr.map_eq_bot_iff]

theorem Vanishes.post (z : v.Vanishes d f) (mid : f.tgt = g.src) : v.Vanishes d (g ⊚ f) :=
  (v.vanishes_comp d mid).mpr (le_trans z.le bot_le)

theorem Vanishes.pre (z : v.Vanishes d g) (mid : f.tgt = g.src) : v.Vanishes d (g ⊚ f) := by
  rw [Vanishes,v.redArr_comp d mid,Arr.im_comp]
  exact le_bot_iff.mp ((Arr.map_le_im ..).trans z.le)

theorem Vanishes.of_epi (z : v.Vanishes d (g ⊚ f)) (mid : f.tgt = g.src)
    (e : (v.redArr d f).Epi) : v.Vanishes d g := by
  rw [Vanishes,v.redArr_comp d mid,Arr.im_comp,e,
    show (v.redArr d f).tgt = (v.redArr d g).src from by wt] at z
  exact z

theorem Vanishes.of_mono (z : v.Vanishes d (g ⊚ f)) (mid : f.tgt = g.src)
    (m : (v.redArr d g).Mono) : v.Vanishes d f :=
  le_bot_iff.mp (((v.vanishes_comp d mid).mp z).trans (le_of_eq m))

theorem localEpi_from_two (hd : 0 < d)
    (span : (f.copair g).Epi) (mf : f.tgt = k.src) (mg : g.tgt = k.src)
    (epi : v.LocalEpi k) (z : v.Vanishes d (k ⊚ g)) :
    v.LocalEpi (k ⊚ f) := by
  apply localEpi_of_red hd
  have span' : f.im ⊔ g.im = k.src.full := by
    rw [← Arr.im_copair (mf.trans mg.symm),span]
    wt
  rw [Arr.Epi,← sup_bot_eq (a := (v.redArr d (k ⊚ f)).im), ← z]
  rw [v.im_redArr d (Arr.tgt_comp ..), v.im_redArr d (Arr.tgt_comp ..), Arr.im_comp,
    Arr.im_comp, ← Arr.map_sup, ← Arr.map_sup,span', ← Arr.im, ← v.im_redArr d rfl, epi d hd.le]
  wt

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
