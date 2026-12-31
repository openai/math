module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.StripRealize
public import OAI.NumberTheory.Langlands.BlochKato.Square.Viewer
public import OAI.NumberTheory.Langlands.PostBox
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS

/-!
# Single-axis observations of square families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Square.Viewer

open Section Fam ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} {S : Space} {A : Slots G ι S} {B : Surface G}
  {F : Fam B.D} [Scene F] (V : Viewer A F) (P : Post G ι) (i : Bool)

local notation "U" => A.obj (P.get i)
local notation "D" => A.obj (P.get (!i))

structure FilmStrip (x : F) (X : Cut S) : Prop where
  integral : x ≤ F.scalar 0
  apart : Apart P x
  has : (U).Has X
  fresh : Apart (D) X
  eval : V.eval P x = P.cyl A i X

variable {P} {x y : F}

theorem eval_le_of_contact (dx : Apart P x) (dy : Apart P y)
    (ix : x ≤ F.scalar 0) (iy : y ≤ F.scalar 0) (g : F.ell P.w x y = 0) :
    V.eval P y ≤ V.eval P x := by
  rw [V.ell dx dy ix iy, ENNReal.ofReal_eq_zero] at g
  exact Cut.gap_eq_zero.mp (le_antisymm g (Cut.gap_nonneg ..))

theorem coSlot_eval (d : Apart P x) (le : x ≤ F.scalar 0) :
    coSlot P.w x = (P.box A).size (V.eval P x) := by
  have e : Apart P (F.scalar 0) :=
    (P.supported.apart (by intro g _; simp))
  rw [coSlot_eq_ell (by simpa), val_free, V.ell e d le_rfl le,
    ENNReal.toReal_ofReal (Cut.gap_nonneg ..),
    V.eval_free, Cut.gap_of_ge (V.has P x).1]
  rfl

namespace FilmStrip

variable {V i} {X Y : Cut S} (h : A.Seams)
include h

theorem cost (f : V.FilmStrip P i x X) :
    coSlot P.w x = (U).size X * max (P.w (!i)) 0 := by
  rw [V.coSlot_eval f.apart f.integral, f.eval, P.box_eq _ i, Post.cyl,
    Ivl.size_cyl f.has (A.bare_obj _) (P.apart_objs h i) f.fresh, h.mds.rk_obj]
  rfl

omit h in
theorem extend (f : V.FilmStrip P i x X)
    (d : Apart P y) (le : x ≤ y) (e : y ≤ F.scalar 0)
    (contact : F.ell P.w y x = 0) : V.FilmStrip P i y X where
  apart := d
  integral := e
  has := f.has
  fresh := f.fresh
  eval := by
    rw [← f.eval]
    refine le_antisymm ?_ (V.eval_le_of_contact d f.apart e f.integral contact)
    exact sup_eq_left.mp ((V.eval_inf f.apart d).symm.trans
      (congrArg _ (inf_of_le_left le)))

omit h in
theorem inf (f : V.FilmStrip P i x X) (g : V.FilmStrip P i y Y) :
    V.FilmStrip P i (x ⊓ y) (X ⊔ Y) where
  integral := inf_le_left.trans f.integral
  apart := (f.apart.prod g.apart).map (fun p => p.1 ⊓ p.2) fun s =>
    ((F.ren s).iso.map_inf x y).symm
  has := f.has.sup g.has
  fresh := f.fresh.supK g.fresh
  eval := by rw [V.eval_inf f.apart g.apart, f.eval, g.eval]
             exact (Ivl.cyl_sup _ (A.bare_obj _) f.fresh g.fresh).symm

theorem sup (f : V.FilmStrip P i x X) (g : V.FilmStrip P i y Y) :
    V.FilmStrip P i (x ⊔ y) (X ⊓ Y) where
  integral := sup_le f.integral g.integral
  apart := (f.apart.prod g.apart).map (fun p => p.1 ⊔ p.2) fun s =>
    ((F.ren s).iso.map_sup x y).symm
  has := f.has.inf g.has
  fresh := f.fresh.infK g.fresh
  eval := by
    rw [V.eval_sup f.apart g.apart f.integral g.integral, f.eval, g.eval]
    exact (Ivl.cyl_inf f.has g.has (A.bare_obj _) (P.apart_objs h i) f.fresh g.fresh).symm

variable (V P i)

theorem slot (m) :
    V.FilmStrip P i (V.slot i m) (A.slot (P.get i) m) where
  integral := V.slot_le ..
  apart := P.supported.apart fun _ _ => V.smul_slot ..
  has := h.mds.has_slot ..
  fresh := P.apart_obj_slot h ..
  eval := V.eval_slot ..

theorem free : V.FilmStrip P i (F.scalar 0) (U).lo where
  integral := le_rfl
  apart := P.supported.apart fun _ _ => smul_scalar ..
  has := ⟨le_rfl, (U).le⟩
  fresh := (P.apart_objs h i).loK
  eval := by simp

end FilmStrip
end Square.Viewer
end OAI.NumberTheory.Langlands.BlochKato
