module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Tile
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Eval
import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Cylinder
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Stamping tiles

The geometric tile is represented by an evaluable template.
For center bags this shows a geometric formula for the joint.
Even on **zero** slots, stamps exist as templates and lift
correctly to ambient slots.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Gallery
open Sheet OAI.NumberTheory.HeckeWeil.AR
attribute [local instance_reducible] Scale.raw

variable {s : Kit} {G : Sheet} {Φ : s.N.Map G}
  [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP]
variable (g : Gallery Φ)

open Ends

variable {C J : Type} [Fintype C] [Fintype J]

private def stepTpl (k : Fin 3) : Ends (g.Tpl Bool 1) :=
  layer ⊤ g.d.pair.ends k

private def symbol : Token C → Ends (g.Tpl C 1)
  | .empty => ⟨⊥, ⊥⟩
  | .layer i k => (g.stepTpl k).map (g.d.r.cyl i)

/-- Template for a tile. -/
def stamp (b : Bag C) : Ends (g.Tpl C 1) := fold ⊤ b g.symbol

theorem stamp_le (b : Bag C) : (g.stamp b).lo ≤ (g.stamp b).hi :=
  (valid_fold ..).le

private theorem valid_symbol (t : Token C) : (g.symbol t).Valid ⊤ := by
  cases t with
  | empty => exact ⟨le_rfl, le_top⟩
  | layer i k =>
    have hp : g.d.pair.ends.Valid ⊤ := ⟨g.laws.pair.le, le_top⟩
    exact (hp.layer k).map (g.d.r.cyl_mono i) le_top

private theorem symbol_lift (i : C ↪ J) (t : Token C) :
    g.symbol (Token.lift i t) = (g.symbol t).map (g.d.r.cyl i) := by
  cases t with
  | empty => apply Ends.ext <;> exact (g.d.r.cyl_bot i).symm
  | layer j k =>
    exact Ends.ext (g.d.r.cyl_trans j i _) (g.d.r.cyl_trans j i _)

theorem stamp_lift (i : C ↪ J) (b : Bag C) :
    g.stamp (Bag.lift i b) = (g.stamp b).map (g.d.r.cyl i) := by
  classical
  rw [stamp, stamp, Bag.lift, fold_image, map_fold (fun t _ => g.valid_symbol t) _
    (g.d.r.cyl_bot i) (g.d.r.cyl_sup i) (fun _ _ _ _ => g.d.r.cyl_inf ..), g.d.r.cyl_top]
  exact fold_congr fun t _ => g.symbol_lift i t

private theorem ends_stepTpl (k : Fin 3) :
    g.ends 1 (g.stepTpl k) = g.step k := by
  unfold stepTpl step layer
  split
  · exact Ends.ext (g.eval_bot _) rfl
  split
  · rfl
  · exact Ends.ext rfl (g.eval_top _)

theorem eval_cyl [Nonempty C] [Nonempty J] (i : C ↪ J) (y : Φ.Link)
    (U : g.Tpl C y) :
    g.eval y (g.d.r.cyl i U) = g.S.M.bloat i y.tgt (g.eval y U) :=
  g.natural.eval_cyl i y U

theorem ends_cyl [Nonempty C] [Nonempty J] (i : C ↪ J) (y : Φ.Link)
    (u : Ends (g.Tpl C y)) :
    g.ends y (u.map (g.d.r.cyl i)) = (g.ends y u).map (g.S.M.bloat i y.tgt) :=
  Ends.ext (g.eval_cyl ..) (g.eval_cyl ..)

private theorem ends_symbol [Nonempty C] (t : Token C) :
    g.ends 1 (g.symbol t) = g.token t := by
  cases t with
  | empty => exact Ends.ext (g.eval_bot _) (g.eval_bot _)
  | layer i k => rw [token, symbol, g.ends_cyl, g.ends_stepTpl]; rfl

theorem ends_stamp [Nonempty C] (b : Bag C) :
    g.ends 1 (g.stamp b) = g.tile b := by
  rw [ends, stamp, map_fold (fun t _ => g.valid_symbol t) _
    (g.eval_bot _) (g.eval_sup _) (fun _ _ _ _ => g.eval_inf ..), g.eval_top]
  exact fold_congr fun t _ => g.ends_symbol t

/-- Lift from a possible empty set of slots. -/
theorem cyl_stamp [G.PureRects] [Nonempty J] (i : C ↪ J) (b : Bag C) :
    g.ends 1 ((g.stamp b).map (g.d.r.cyl i)) =
      (g.tile b).map (g.S.M.bloat i 1) := by
  rw [← g.stamp_lift, g.ends_stamp, g.tile_lift]

private theorem stamp_center (R : Type) [Fintype R] :
    g.stamp (Bag.center R) =
      ⟨g.d.r.low g.d.pair.K g.d.pair.T R, g.d.r.high g.d.pair.T R⟩ := by
  classical
  let f (r : R) := g.d.pair.ends.map (g.d.r.cyl (.sectR r Bool))
  rw [stamp, Bag.center, fold_image]
  change fold ⊤ Finset.univ f = _
  have hh : (fold ⊤ Finset.univ f).hi = g.d.r.high g.d.pair.T R :=
    eq_of_forall_le_iff fun x => by
      rw [le_fold_hi, Root.high, Finset.le_inf_iff, and_iff_right le_top]
      rfl
  refine Ends.ext ?_ hh
  rw [fold_lo, hh]; rfl

theorem joint_eq_tile [s.Law] [G.Ranked] (R : Type) [Fintype R] [Nonempty R] :
    g.joint R = g.tile (Bag.center R) := by
  rw [← g.ends_stamp, stamp_center]
  apply Ends.ext
  · exact d1_eq_zero.mp ((g.d1_eval (.refl _) 1 _ _).trans (g.laws.boxK R))
  · exact congrArg (g.eval 1) (g.laws.boxT R)

end OAI.NumberTheory.BSD.RADCOM.C10.Gallery
