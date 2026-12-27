module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Saddle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Damps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Away
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.OnSlot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tray.Twin.Trim

/-!
Damping on band sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

open Wafer

variable {C : Context} {W : WX C}

private lemma common {a b c d : W.Box}
    (f : a.Refines b) (f' : c.Refines d)
    (u : a.Refines c) (v : b.Refines d)
    (tb : b.toTray = a.toTray) (tc : c.toTray = a.toTray) (td : d.toTray = a.toTray)
    (blank : a.Blank)
    {p g : Cut W.T}
    (guard : IsGuard (RΓ (W.XG (.clear _) a.w)) (p :: a.ps) g)
    (x : a.d + p.val = b.d) (y : c.d + p.val = d.d) (pay : b.d + g.val ≤ d.d) :
    Damps f.hom f'.hom u.hom v.hom := by
  obtain ⟨t,a⟩ := a
  obtain ⟨tb',b⟩ := b
  obtain ⟨tc',c⟩ := c
  obtain ⟨td',d⟩ := d
  change tb' = t at tb; subst tb'
  change tc' = t at tc; subst tc'
  change td' = t at td; subst td'
  change (t.box a).Refines (t.box b) at f
  change (t.box c).Refines (t.box d) at f'
  change (t.box a).Refines (t.box c) at u
  change (t.box b).Refines (t.box d) at v
  erw [f.hom_map, f'.hom_map, u.hom_map, v.hom_map]
  exact damps_sections blank.regular guard x y pay _ _ _ _

namespace WireBox

variable {A B : W.WireBox} {g : W.Cap}

lemma Saddle.cross (h : A.Saddle B g) (r : A.Refines B) (va : A.Valid)
    (v : W.Plc) {k l k' l' : W.Depth} (hk : k' ≤ k) (hl : l' ≤ l)
    (pay : v.get g ≤ k-k') (eq : l-k = l'-k') :
    Damps (r.boxB v k l).hom (r.boxB v k' l').hom
      (A.refinesB v hk hl).hom (B.refinesB v hk hl).hom := by
  obtain ⟨tray, p, delta, g', gg, twin⟩ := h
  have x (k l) : (A.boxB v k l).d + p.val = (B.boxB v k l).d := by
    rw [boxB_d, boxB_d, add_right_comm, delta, pole, r.root, pole]
  refine common _ _ _ _ ?_ ?_ ?_ (va.blankB ..)
    (twin.trim A.root v (l-k) _ g gg pay) (x ..) (x ..) ?_
  · rw [boxB_tray, boxB_tray, tray]; unfold mark; rw [r.root]
  · rw [boxB_tray, boxB_tray, eq]
  · rw [boxB_tray, boxB_tray, eq, tray]; unfold mark; rw [r.root]
  rw [boxB_d, boxB_d, r.root, add_assoc]
  change _ + (_ + B.pole (v.single ((k-k') ⊔ 0))) ≤ _
  rw [sup_eq_left.mpr (sub_nonneg.mpr hk), ← map_add, ← Places.single_add,
    show -k + (k-k') = -k' by abel]

end WireBox

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
