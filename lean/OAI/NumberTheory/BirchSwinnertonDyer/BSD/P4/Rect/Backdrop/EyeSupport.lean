module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.See
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.FlySupport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bungee

/-!
# Support for the section reading

Reading to a step and splitting at the quotient need no support
beyond the footprint itself.
See `FlySupport` for other results using halo.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open Log Wide

variable {C : Context}

namespace Backdrop

variable (D : Backdrop C) (Y : Primary)

theorem see_over (s I c) {a} (ha : (D.wide Y s c).High a) :
    (D.see Y s I c ha).over (C.inBlockQ (D.foot s.face)) := by
  by_cases h : Here C s.face
  · exact D.glider_see Y h I c ha
  rw [show D.see Y s I c ha = 0 from (D.K_out Y (.step s I) h).eq_of_tgt ..]
  intro i j; exact zero_mem _

theorem see_splits_over {s : Scene} (hs : Here C s.face) {q r} (le : q ≤ r) {a}
    (ha : (D.wide Y s q).High a) (hb : (D.wide Y s r).High a) :
    ∃ w : Splitting ((payQ C).map ((Ribbon.res C (D.deed Y s q) (D.deed Y s r)).onE ha hb
      ((Ribbon.primary_le_fits (D.ribbon_valid hs) le Y).refl _)))
      (D.see Y s ⟨q,r⟩ r hb), w.Over (C.inBlockQ (D.foot s.face)) := by
  exact D.peg_splits Y hs le ha hb

end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
