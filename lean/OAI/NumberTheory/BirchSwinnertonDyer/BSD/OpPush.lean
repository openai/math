module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Dab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section

/-!
# Pushing arrows through glass

`W.pushXMap g` pushes ordinary arrows on the ambient word.
`x.pushDab g` inside Tray (or `W.pushDab g w` on the ambient word)
bundles the underlying dab; use `.map` and `.sat` for pushing arrows.

Composition and identity equations are provided for `moreDab`, which
works for extension of glass (of which `pushDab` is a special case).
`.txn` agrees with comparison by `txn_pushDab`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD
open SharedCat P2

section
open Limits
variable {I T : Type*} [Finite I] [LinearOrder I]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y : Sh I T C}

set_option backward.isDefEq.respectTransparency false

private lemma slot_id (X : Sh I T C) (ps) :
    ((Dab.canon (F := 𝟭 C) (Y := X) rfl).slot ps) = Dab.canon rfl := by
  refine Dab.slot_unique _ _ _ ((Dab.map_eq ..).mpr ?_)
  exact (Category.comp_id (QSlot.π X ps)).trans (Category.id_comp _).symm

private lemma sat_id {F : C ⥤ C} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (e : F = 𝟭 C) {ps qs d}
    (f : Sat (QSlot X ps) (QSlot Y qs) d) :
    ((Dab.canon (Sh.push_id_obj e X)).slot ps).sat
      ((Dab.canon (Sh.push_id_obj e Y)).slot qs) f = f := by
  subst F
  rw [slot_id,slot_id]
  refine (Dab.sat_eq ..).mpr (Sat.ext (fun x y h => ?_))
  exact (Category.comp_id (f.app x y h)).trans (Category.id_comp _).symm

end

namespace P4.WX

variable {C : Context} (W : WX C) (g : Glass C.R)

abbrev moreDab (k : g.Over) (w) : Dab (k.change W) (W.XG g w) (W.XG (g.trans k) w) :=
  .canon (W.XG_trans ..).symm

lemma txn_moreDab (k : g.Over) (w) :
    (W.moreDab g k w).txn = W.moreX g k w := Dab.txn_canon _

abbrev pushDab (w) : Dab (g.change W) (W.XG (.clear _) w) (W.XG g w) :=
  W.moreDab (.clear _) g w

lemma txn_pushDab (w) : (W.pushDab g w).txn = W.pushX g w := W.txn_moreDab (.clear _) g _

namespace Tray
variable {W}
variable (x : W.Tray)

abbrev moreDab (k : g.Over) : Dab (k.change W) (x.slotG g) (x.slotG (g.trans k)) :=
  (W.moreDab g k x.w).slot x.ps

lemma txn_moreDab (k : g.Over) :
    (x.moreDab g k).txn = x.moreSlot g k := Dab.txn_slot_canon ..

abbrev pushDab : Dab (g.change W) x.slot (x.slotG g) :=
  x.moreDab (.clear _) g

lemma txn_pushDab : (x.pushDab g).txn = x.pushSlot g := x.txn_moreDab (.clear _) g

variable (y : W.Tray) {d : W.T}

lemma moreDab_id_sat (f : Sat (x.slotG g) (y.slotG g) d) :
    (x.moreDab g (.id _)).sat (y.moreDab g (.id _)) f = f :=
  sat_id (Glaze.Chg.id_change _ W) f

lemma moreDab_id_map (f : x.slotG g ⟶ y.slotG g) :
    (x.moreDab g (.id _)).map (y.moreDab g (.id _)) f = f := by
  simpa only [Dab.nat_sat, Sat.nat_ofNat] using
    congrArg Sat.nat (x.moreDab_id_sat g y (.ofNat f))

variable (k : g.Over) (l : k.Over)

lemma moreDab_trans_sat (f : Sat (x.slotG g) (y.slotG g) d) :
    (x.moreDab g (k.trans l)).sat (y.moreDab g (k.trans l)) f =
      (x.moreDab (g.trans k) l).sat (y.moreDab (g.trans k) l)
        ((x.moreDab g k).sat (y.moreDab g k) f) :=
  Dab.canon_comp_slot_sat (W.XG_trans ..).symm (W.XG_trans ..).symm
    (W.XG_trans ..).symm (W.XG_trans ..).symm (k.comp_change l W).symm f

lemma moreDab_trans_map (f : x.slotG g ⟶ y.slotG g) :
    (x.moreDab g (k.trans l)).map (y.moreDab g (k.trans l)) f =
      (x.moreDab (g.trans k) l).map (y.moreDab (g.trans k) l)
        ((x.moreDab g k).map (y.moreDab g k) f) := by
  rw [← Sat.nat_ofNat f, ← Dab.nat_sat, ← Dab.nat_sat, ← Dab.nat_sat, moreDab_trans_sat]

end Tray

section
variable {x y : W.α → Wrd W.I} {d : W.T}

lemma moreDab_id_sat (f : Sat (W.XG g x) (W.XG g y) d) :
    (W.moreDab g (.id _) x).sat (W.moreDab g (.id _) y) f = f := by
  simpa only [Tray.moreDab, Dab.slot_nil] using!
    Tray.moreDab_id_sat g (⟨x,[]⟩ : W.Tray) ⟨y,[]⟩ f

lemma moreDab_id_map (f : W.XG g x ⟶ W.XG g y) :
    (W.moreDab g (.id _) x).map (W.moreDab g (.id _) y) f = f := by
  simpa only [Tray.moreDab, Dab.slot_nil] using!
    Tray.moreDab_id_map g (⟨x,[]⟩ : W.Tray) ⟨y,[]⟩ f

variable (k : g.Over) (l : k.Over)

lemma moreDab_trans_sat (f : Sat (W.XG g x) (W.XG g y) d) :
    (W.moreDab g (k.trans l) x).sat (W.moreDab g (k.trans l) y) f =
      (W.moreDab (g.trans k) l x).sat (W.moreDab (g.trans k) l y)
        ((W.moreDab g k x).sat (W.moreDab g k y) f) := by
  simpa only [Tray.moreDab, Dab.slot_nil] using!
    Tray.moreDab_trans_sat g (⟨x,[]⟩ : W.Tray) ⟨y,[]⟩ k l f

lemma moreDab_trans_map (f : W.XG g x ⟶ W.XG g y) :
    (W.moreDab g (k.trans l) x).map (W.moreDab g (k.trans l) y) f =
      (W.moreDab (g.trans k) l x).map (W.moreDab (g.trans k) l y)
        ((W.moreDab g k x).map (W.moreDab g k y) f) := by
  simpa only [Tray.moreDab, Dab.slot_nil] using!
    Tray.moreDab_trans_map g (⟨x,[]⟩ : W.Tray) ⟨y,[]⟩ k l f

end

variable {x y : W.α → Wrd W.I} (f : W.XG (.clear _) x ⟶ W.XG (.clear _) y)

abbrev pushXMap : W.XG g x ⟶ W.XG g y :=
  (W.pushDab g x).map (W.pushDab g y) f

lemma pushXMap_clear : W.pushXMap (.clear _) f = f :=
  W.moreDab_id_map (.clear _) f

lemma pushXMap_natRel :
    (W.pushX g x).NatRel (W.pushX g y) f (W.pushXMap g f) := by
  rw [← txn_pushDab, ← txn_pushDab]
  exact Dab.natRel _ _ _

lemma pushXMap_more (k : g.Over) :
    (W.moreX g k x).NatRel (W.moreX g k y) (W.pushXMap g f)
      (W.pushXMap (g.trans k) f) := by
  have e : W.pushXMap (g.trans k) f =
      (W.moreDab g k x).map (W.moreDab g k y) (W.pushXMap g f) :=
    W.moreDab_trans_map (.clear _) g k f
  rw [← txn_moreDab, ← txn_moreDab, e]
  exact Dab.natRel _ _ _

end P4.WX
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
