module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Formula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlayRes

/-!
# Comparing ribbon and tree-wire restriction
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat _root_.CategoryTheory CategoryTheory
variable {C : Context} {W : WX C}

namespace WX

open Pose.Lays
attribute [local irreducible] Γ Γmap

lemma Box.SendsG.hom_eq_res_word {x y : W.Box} (h : x.Sends y)
    (r : QSlot.Restr (W.trunk x.w) x.ps y.ps) (k) :
    h.hom =
      (Sat.ofNat (sendWord h.w (QSlot.res _ _ _ r))).Γ.app x.d y.d k := by
  obtain ⟨⟨_,_⟩,_⟩ := y
  cases h.w
  rw [Box.SendsG.hom_def,h.chart_eq_res r]
  rfl

namespace Pose.Lays

variable [Nonempty W.α]
variable {p q : W.Pose} {X Y : W.α → Ribbon}
variable (hx : p.Lays X) (hy : q.Lays Y)
variable (h : ∀ i, (X i).Restrict (Y i))
variable {a b : W.Cap}
include hx hy h

lemma sends (le : a ≤ b) :
    (hx.wireBox.boxE a).Sends (hy.wireBox.boxE b) :=
  .of_restr (hx.w_eq hy fun i => (h i).word)
    (hx.spokes_restr hy (fun i => (h i).star) hx.valid_word)
    (sub_nonneg.mp (hx.restrict_gain hy h le))

lemma onE_sends (le : a ≤ b) :
    hx.OnE hy a b (fun i => Ribbon.res C (X i) (Y i)) (hx.sends hy h le).hom :=
  (hx.onE_restrict hy h le).congr (fun _ => rfl)
    ((hx.sends hy h le).hom_eq_res_word
      (hx.spokes_restr hy (fun i => (h i).star) hx.valid_word) _).symm

lemma onE_res (a : W.Cap) (i)
    (r : ((X i).wireData C).Refines ((Y i).wireData C))
    (ha hb p) :
    (Ribbon.res C (X i) (Y i)).onE ha hb p =
      (((X i).wire C).dressE (a i)).res (((Y i).wire C).dressE (a i)) := by
  exact ((hx.onE_sends hy h (a := a) le_rfl).sees i ha hb).symm.trans
    ((hx.records.seesE a i ha).send_res_of_works
      (hy.records.seesE a i hb) _
      (PlayG.works_res (hx.records.seesE a i ha).valid (hy.records.seesE a i hb).valid (r.cellE _) _))

end Pose.Lays
end WX

namespace Ribbon.Restrict

variable {X Y : Ribbon}

lemma consonant (h : X.Restrict Y) (hx : X.Valid C) (hy : Y.Valid C)
    (r : (X.wireData C).Refines (Y.wireData C)) :
    res C X Y = (X.wire C).res (Y.wire C) := by
  obtain ⟨v,f,g⟩ := (hx.block.covers.and hy.block.covers).exists
  have : Nonempty v.w.α := ⟨v.i⟩
  have := f.one
  obtain ⟨_,x⟩ := f.lays hx
  obtain ⟨_,y⟩ := g.lays hy
  refine Wide.Hom.ext_E _ _ fun a => ?_
  obtain ⟨b,hb,ab⟩ := (X.wide C).exists_high_ge a
  obtain ⟨c,hc,bc⟩ := (Y.wide C).exists_high_ge b
  refine ⟨c,c,ab.trans bc,hb.mono bc,hc,(h.fits hx hy).le le_rfl,
    (hx.wire.res_fits hy.wire r).le le_rfl,?_⟩
  exact (x.onE_res y (fun _ => h) (P2.Ctrl.const _ c) Classical.ofNonempty r ..).trans
    (hx.wire.res_onE hy.wire r _ _ le_rfl).symm

end Ribbon.Restrict
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
