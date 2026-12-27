module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Portal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic

/-!
# Composition on the primary deck
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Raw
open P4

variable {C : Context} {D E F : Sheet C} {a b s : Spokes} {c d e : ℝ}

lemma Pass.deckLink (h : Pass D E a b) (w : a.CanSwitch b c d) (A) :
    Ribbon.Link C (D.insert a A c) (E.insert b A d) :=
  Ribbon.primary_link (D.valid h.src) (E.valid h.trg) h.star h.sheet w A

namespace Sheet

@[reassoc] lemma deckRes_deckRes (h : Pass D E a b) (k : Pass E F b s)
    (w : a.CanSwitch b c d) (z : b.CanSwitch s d e) (A p n) :
    D.deckRes E a b A c d p n ≫ E.deckRes F b s A d e p n =
      D.deckRes F a s A c e p n := by
  unfold deckRes Ribbon.freezeMap
  rw [← Wide.Hom.push_comp, (h.deckLink w A).comp (k.deckLink z A)]

lemma deckRes_self (D : Sheet C) (ha : Valid C a) (A c p n) :
    D.deckRes D a a A c c p n = 𝟙 _ := by
  unfold deckRes Ribbon.freezeMap
  rw [Ribbon.res_self ((D.valid ha).tag _), Wide.Hom.push_id]

end Sheet
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
