module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Extend
public import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Map
public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Defect
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.RedPlus

/-!
# Two-isogeny pullback calculus
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Completion
open Sheet Coh Filter Topology

variable {W : Coh}


structure Pad (X Y : W.C.Ob) (f g : W.C.Arr) where
  V : W.C.Ob
  l : W.C.Arr
  r : W.C.Arr
  l_on : l :ₒ V ⟶ X
  r_on : r :ₒ V ⟶ X
  f_on : f :ₒ X ⟶ Y
  g_on : g :ₒ X ⟶ Y
  pb : IsPullback l r f g

namespace Pad
variable {X Y : W.C.Ob} {f g : W.C.Arr}

def make (hf : f :ₒ X ⟶ Y) (hg : g :ₒ X ⟶ Y) : Pad X Y f g :=
  Classical.choice (by
    obtain ⟨l,r,pb⟩ := exists_isPullback (hf.tgt.trans hg.tgt.symm)
    exact ⟨⟨l.src,l,r,⟨rfl,pb.top.trans hf.src⟩,⟨pb.left.symm,pb.bot.trans hg.src⟩,hf,hg,pb⟩⟩)

variable (p : Pad X Y f g)

@[wt] theorem src_l : p.l.src = p.V := p.l_on.src
@[wt] theorem tgt_l : p.l.tgt = X := p.l_on.tgt
@[wt] theorem src_r : p.r.src = p.V := p.r_on.src
@[wt] theorem tgt_r : p.r.tgt = X := p.r_on.tgt

abbrev flip : Pad X Y g f := ⟨_,_,_,p.r_on,p.l_on,p.g_on,p.f_on,p.pb.flip⟩

theorem comm : f ⊚ p.l = g ⊚ p.r := p.pb.comm

open Classical in
def lift (a b : W.C.Arr) : W.C.Arr :=
  if h : ∃ k : W.C.Arr, (k :ₒ a.src ⟶ p.V) ∧ p.l ⊚ k = a ∧ p.r ⊚ k = b then h.choose
  else a.src.zero p.V

structure Lifts (Z : W.C.Ob) (a b k : W.C.Arr) : Prop where
  on : k :ₒ Z ⟶ p.V
  left : p.l ⊚ k = a
  right : p.r ⊚ k = b

attribute [wt_fwd] Lifts.on

theorem lifts {Z} {a b} (ha : a :ₒ Z ⟶ X) (hb : b :ₒ Z ⟶ X) (sq : f ⊚ a = g ⊚ b) :
    p.Lifts Z a b (p.lift a b) := by
  have h := p.pb.lift (ha.tgt.trans p.f_on.src.symm) (hb.tgt.trans p.g_on.src.symm) sq
  rw [src_l] at h
  rw [lift,dite_eq_left h,← ha.src]
  exact ⟨h.choose_spec.1,h.choose_spec.2.1,h.choose_spec.2.2⟩

structure Regular (_ : Pad X Y f g) : Prop where
  fst : W.Isogeny X Y f
  snd : W.Isogeny X Y g

namespace Regular
attribute [wt_fwd] fst snd

variable {p} (h : p.Regular)
include h

theorem flip : p.flip.Regular := ⟨h.snd,h.fst⟩

theorem left : W.Isogeny p.V X p.l := by
  have b := h.fst.source
  have η := p.pb.map W.η
  exact ⟨b.of_mono p.l_on (p.pb.mono_iff.mpr h.snd.mono), b, p.l_on,
    η.mono_iff.mpr h.snd.generic.mono,η.epi h.snd.generic.epi⟩

theorem right : W.Isogeny p.V X p.r := h.flip.left

theorem degree : 2 * W.d X - W.d Y ≤ W.d p.V := by
  have e := W.charge.val f.im g.im
  have both := h.fst.comp h.left
  rw [p.pb.inf_im, W.d_im h.fst.on.src h.fst.mono, W.d_im h.snd.on.src h.snd.mono,
    W.d_im both.on.src both.mono] at e
  have le : W.charge (f.im ⊔ g.im) ≤ W.d Y := by
    rw [← W.charge_full]
    refine W.charge_le (sup_le (by wt) (by wt)) (le_refl Y.full) ?_
    rwₒ [W.η.cut_sup,W.η.cut_imT,W.η.cut_imT,h.fst.generic.epi,h.snd.generic.epi,
      W.η.tgt_arr,W.η.tgt_arr,h.fst.on.tgt,h.snd.on.tgt,sup_idem,W.η.cut_fullT]
  linarith

variable [W.Strict] {v : W.Place}

theorem red_joint (v : W.Place) (d : ℝ) :
    (v.redArr d p.l).ker ⊓ (v.redArr d p.r).ker = ⊥ := by
  have sat : W.Saturated (X ⊞ X) (p.l.pair p.r).im := by
    rw [p.pb.exact.eq]
    exact h.fst.target.saturated_ker (by wt)
  have ex : ShortExact (p.l.pair p.r) ((X ⊞ X).proj (p.l.pair p.r).im) :=
    ⟨⟨by wt,(Ob.ker_proj sat.le).symm⟩,p.pb.mono,by wt⟩
  have m := (v.shortExact_redArr d ex (by rw [Ob.tgt_proj]; exact sat.bundle)).mono
  rwₒ [Arr.Mono,Place.redArr_pair,Arr.ker_pair] at m
  exact m

theorem local_left (iso : v.LocalIso g) : v.LocalIso p.l := by
  intro d hd
  apply (h.left.defect_zero v hd).mp
  apply (v.defect_zero_mono hd p.l_on h.left.source h.left.target h.left.generic.mono).mpr
  have le := Arr.ker_le_ker_comp (v.redArr d f) (v.redArr d p.l)
  rwₒ [← Place.redArr_comp,p.comm,Place.redArr_comp,(iso d hd).mono.ker_comp] at le
  exact (inf_eq_left.mpr le).symm.trans (h.red_joint v d)

theorem local_right (iso : v.LocalIso f) : v.LocalIso p.r :=
  h.flip.local_left iso

end Regular
end Pad
end OAI.NumberTheory.BSD.RADCOM.Completion
