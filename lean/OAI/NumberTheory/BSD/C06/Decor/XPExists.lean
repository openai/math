module

public import OAI.NumberTheory.BSD.C06.Decor.XP
public import OAI.NumberTheory.BSD.C06.XP.BoxOK
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
import OAI.NumberTheory.BSD.C06.Decor.XPExtend
import OAI.NumberTheory.BSD.C06.Decor.BLexCurry
import OAI.NumberTheory.BSD.C06.XP.Map
import OAI.NumberTheory.BSD.C12.BLex.XPExistence

/-!
# Existence of external product decorations

* `x.exists_forms`: arithmetic form on the given generic product.
* `x.exists_lifts`: decorated analog (exact data).
* For partial decorations, apply `Forms.exists_coat`
  after obtaining the form.
-/

public section

namespace OAI.NumberTheory.BSD.LexMod.XP₂
open AG

variable {A : AC} [A.Tensor]
variable {D E' K : A.Decor} [K.Lawful]

section

variable {S T R : LexChart}
variable {p : AG.Hom R.X S.X} {q : AG.Hom R.X T.X}
variable {F : LexMod S A.G} {G : LexMod T A.G} {H : LexMod R A.G}

variable {k : Type} [CommRing k] [Over k S.X] [Over k T.X] [Over k R.X]
variable [XPAPI]

theorem Forms.exact {x : XP₂ p q F G H}
    {m : BLex.Form A F} {n : BLex.Form A G} {o : BLex.Form A H}
    (hx : x.Forms m n o) (h : ProductOK₂ k p q)
    (hm : m.Exact) (hn : n.Exact) :
    o.Exact :=
  hx.toXP.over.exact h hm hn

variable [LexCogenAPI]

theorem exists_forms (x : XP₂ p q F G H) (h : ProductOK₂ k p q)
    (m : BLex.Form A F) (n : BLex.Form A G) :
    ∃ o, x.Forms m n o := by
  have b : BLex.Balanced k m.toBLex n.toBLex :=
    (BLex.balanced_iff_gen ..).mpr (x.balanced h.left h.right)
  let y := (h.canBXP_balanced b).xp
  have hz := y.forms.transport (.refl _) (.refl _) _
    (y.gen.isMap_compare x h.dense)
  rw [BLex.Form.transport_refl, BLex.Form.transport_refl,
    BLex.Form.toBLex_form, BLex.Form.toBLex_form] at hz
  exact ⟨_, hz⟩

theorem exists_lifts (x : XP₂ p q F G H) (h : ProductOK₂ k p q)
    (t : D.Tensor E' K) [t.Lawful] (d : D.Lift F) (e : E'.Lift G) :
    ∃ c, x.Lifts t d e c := by
  obtain ⟨o,hx⟩ := x.exists_forms h d.form e.form
  have ho := hx.exact h d.exact_form e.exact_form
  obtain ⟨c,_,hc⟩ := hx.exists_lift h.dense ho t
  exact ⟨c,hc⟩

end

open RankCircuits.EC (Geo)

variable {E : Geo} {s₁ s₂ s : Scope}
variable {F : LexMod (widthChart E s₁) A.G} {G : LexMod (widthChart E s₂) A.G}
variable {H : LexMod (widthChart E s) A.G}
variable [XPAPI] [XPStageAPI]

theorem Forms.exact_box {x : IsBox₂ F G H}
    {m : BLex.Form A F} {n : BLex.Form A G} {o : BLex.Form A H}
    (hx : x.Forms m n o) (h : FParts₂ s₁ s₂ s)
    (hm : m.Exact) (hn : n.Exact) :
    o.Exact :=
  hx.exact (h.boxOK E) hm hn

variable [LexCogenAPI]

theorem exists_forms_box (x : IsBox₂ F G H) (h : FParts₂ s₁ s₂ s)
    (m : BLex.Form A F) (n : BLex.Form A G) :
    ∃ o, x.Forms m n o :=
  x.exists_forms (h.boxOK E) m n

theorem exists_lifts_box (x : IsBox₂ F G H) (h : FParts₂ s₁ s₂ s)
    (t : D.Tensor E' K) [t.Lawful] (d : D.Lift F) (e : E'.Lift G) :
    ∃ c, x.Lifts t d e c :=
  x.exists_lifts (h.boxOK E) t d e

end OAI.NumberTheory.BSD.LexMod.XP₂
