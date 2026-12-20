module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Wires
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Test

/-!
# Simultaneous wire tests
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Sheet Ob Arr
namespace Wires
variable {C D : Sheet} (w : Wires C)
variable {f g a b : C.Arr} {U V : C.Cut} {X Y Z : C.Ob}

theorem comp_any (wg : w.Has g) (wf : w.Has f) : w.Has (g ⊚ f) := by
  by_cases e : g.src = f.tgt
  · exact w.comp e.symm wg wf
  · rw [comp_of_ne e]; exact w.zero ..

theorem pair (mid : a.src = b.src) (wa : w.Has a) (wb : w.Has b) : w.Has (a.pair b) :=
  w.add ⟨mid,rfl⟩ (w.comp_any (w.inl ..) wa) (w.comp_any (w.inr ..) wb)

theorem exists_cover (f : C.Arr) :
    ∃ U a b, w.Has a ∧ w.Has b ∧ Cover f U a b :=
  ⟨_,_,_, w.fst .., w.snd .., Cover.graph f⟩

theorem simultaneous (mid : f.src = g.src) :
    ∃ U a b c, w.Has a ∧ w.Has b ∧ w.Has c ∧ Cover f U a b ∧ Cover g U a c := by
  obtain ⟨U,a,d,wa,wd,h⟩ := w.exists_cover (f.pair g)
  refine ⟨U, a, f.tgt.fst g.tgt ⊚ d, f.tgt.snd g.tgt ⊚ d, wa,
    w.comp_any (w.fst ..) wd, w.comp_any (w.snd ..) wd,
    ⟨⟨h.mid,h.src,rfl,h.full,?_⟩, h.surj⟩,
    ⟨⟨h.mid,h.src.trans mid,rfl,h.full,?_⟩, by rw [← mid]; exact h.surj⟩⟩
  · intro x hx
    rw [comp_apply, ← h.eq x hx, fst_comp_pair_apply rfl rfl]
  · intro x hx
    rw [comp_apply, ← h.eq x hx, snd_comp_pair_apply rfl rfl mid]

theorem add_cover (p : f.Par g) :
    ∃ U a b c, w.Has a ∧ w.Has b ∧ w.Has c ∧ b.Par c ∧
      Cover f U a b ∧ Cover g U a c ∧ Cover (f + g) U a (b + c) := by
  obtain ⟨U,a,b,c,wa,wb,wc,h,k⟩ := w.simultaneous p.src
  have q : b.Par c := ⟨h.mid.symm.trans k.mid,h.tgt.trans (p.tgt.trans k.tgt.symm)⟩
  refine ⟨_,_,_,_,wa,wb,wc,q,h,k, ⟨h.mid,h.src,h.tgt,h.full,?_⟩, h.surj⟩
  intro x hx
  rw [add_apply p, h.eq x hx, k.eq x hx, add_apply q]

theorem comp_cover (mid : f.tgt = g.src) :
    ∃ U a b c, w.Has a ∧ w.Has b ∧ w.Has c ∧
      Cover f U a b ∧ Test g U b c ∧ Cover (g ⊚ f) U a c := by
  obtain ⟨U,a,b,c,wa,wb,wc,h,k⟩ := w.simultaneous (show f.src = (g ⊚ f).src from rfl)
  refine ⟨_,_,_,_,wa,wb,wc,h,
    ⟨h.mid.symm.trans k.mid, h.tgt.trans mid, k.tgt, h.mid ▸ h.full, ?_⟩, k⟩
  intro x hx
  rw [← h.eq x hx]
  exact k.eq x hx

end Wires

end OAI.NumberTheory.BSD.RADCOM.Builder
