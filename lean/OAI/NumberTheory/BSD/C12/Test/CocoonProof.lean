module
public import OAI.NumberTheory.BSD.C12.Test.Cocoon
public import OAI.NumberTheory.BSD.C12.Diag.Spec
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.XP.Stage
import OAI.NumberTheory.BSD.C12.Test.RegularB
import OAI.NumberTheory.BSD.C06.Decor.WrapBox
import OAI.NumberTheory.BSD.C06.Decor.XPExists
import OAI.NumberTheory.BSD.C12.BLex.XPProperties

/-!
# Cocoon products

Given two Cocoon families, regular at rotation one, construct a
product-family Cocoon. Fix a generic box witness. Each pair of forms
then extends across that witness, and the coat at rotation
one also extends. Rotating this coat matches the corresponding
product form, by the comparison theorem for pushed decorations on
external products (`Coats.push_form_eq_box`).
-/

noncomputable section
open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.Deck.Screen

open LexMod (XPAPI XPStageAPI)

variable [_root_.OAI.NumberTheory.BSD.DiagramAPI] [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI]
  [_root_.OAI.NumberTheory.BSD.LexCogenAPI] [_root_.OAI.NumberTheory.BSD.LexMod.XPAPI]
  [_root_.OAI.NumberTheory.BSD.LexMod.XPStageAPI]

theorem box_cocoon {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
    {E : Geo} {u v w : Scope}
    (L : s.Cocoon (widthChart E u) f) (R : s.Cocoon (widthChart E v) f)
    (p : FParts₂ u v w) (l : (L.eval 1).Regular s.k) (r : (R.eval 1).Regular s.k) :
    ∃ K : s.Cocoon (widthChart E w) f,
      ∀ z, Nonempty (BLex.IsBox₂ (L.eval z) (R.eval z) (K.eval z)) := by
  let H := L.gen.box w R.gen
  let x : LexMod.IsBox₂ L.gen R.gen H := l.gen.isBox r.gen p
  have own (z) : ∃ o, x.Forms (L.turn z) (R.turn z) o :=
    x.exists_forms_box p ..
  choose m hm using own
  obtain ⟨c, hc⟩ := (hm 1).exists_coat_box p
    l.hasGood r.hasGood (s.tensor f L.b R.b) L.coat R.coat
  have cross (z W h) : (c.obj W h).rep.form z = (m z).obj W := by
    rw [← s.push_form]
    apply hc.push_form_eq_box p (hm 1) l.hasGood r.hasGood _ (hm z)
    intro U V hu hv
    rw [s.push_tensorAs_form, L.push_form, R.push_form]
  exact ⟨⟨H, L.b + R.b, m, c, cross⟩, fun z => ⟨(hm z).toXP⟩⟩

public theorem cocoonAPI : CocoonAPI where
  flag_box L _ flag p l h := by
    obtain ⟨K,b⟩ := box_cocoon L.cocoon flag.cocoon p (l 1)
      (h.iso (flag.cocoonIso 1))
    exact ⟨K,fun z => ⟨(b z).some.congr (.refl _) (flag.cocoonIso z).symm (.refl _)⟩⟩
  full_box L R p l r := by
    obtain ⟨K,b⟩ := box_cocoon L.cocoon R.cocoon p (l 1) (r 1)
    have h := (b 1).some.exact (p.boxOK _) (L.eval_exact 1) (R.eval_exact 1)
    refine ⟨K.full h, fun z => ?_⟩
    rw [K.full_eval]
    exact b z

end OAI.NumberTheory.BSD.Deck.Screen
