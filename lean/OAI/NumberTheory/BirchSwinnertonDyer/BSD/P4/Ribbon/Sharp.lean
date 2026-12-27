module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Buys
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Manifest

/-!
# Sharp guard allowances
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
open P2 P2.Rx P3.Stars

variable {C : Context} {X Y : Ribbon} {v : Place ℚ} {x y : ℝ}

lemma Switch.fits_pays (s : Switch X Y) (hx : X.Valid C) (hy : Y.Valid C)
    {f} (h : X.star.Pays Y.star (X.charge Y) f) :
    (res C X Y).Fits f := by
  exact (s.manifest hx hy h).2

lemma Switch.allows (s : Switch X Y) (hx : X.Valid C) (hy : Y.Valid C)
    (h : X.star.Buys Y.star v x (y - X.charge Y v)) :
    ((res C X Y).localMap v).Allows (-x) (-y) := by
  obtain ⟨_,p,l⟩ := h.exists_pays
  exact (s.fits_pays hx hy p v).allows (by simpa)

variable (hx : X.Valid C) (hy : Y.Valid C) (le : X.star ≤ Y.star) (base : X.base ≤ Y.base)
include hx hy le base

lemma scalar_allows (h : X.star.Buys Y.star v x y) :
    ((res C (X.tag 1) (Y.tag 1)).localMap v).Allows (-x) (-y) :=
  (Switch.scalar le base).allows (hx.tag _) (hy.tag _) (by
    rw [charge_scalar]; simpa)

lemma primary_allows {a b} (c : X.star.CanSwitch Y.star a b) (A)
    (h : X.star.Buys Y.star v x (y - X.star.cost Y.star A v)) :
    ((res C (X.prim A a) (Y.prim A b)).localMap v).Allows (-x) (-y) :=
  (Switch.primary le base c A).allows (hx.tag _) (hy.tag _) h

variable (ne : X.star.root ≠ Y.star.root)
include ne

/-- Sharp allowance, from nonnegative input pole to nonnegative output pole. -/
lemma scalar_allows_poles (hn : 0 ≤ x) (hm : 0 ≤ y)
    (g : Guards (ofSeam (Y.star.spoke X.star.root).seam)
      (ofX (x • Pole.atBase v)) (y • Pole.atBase v)) :
    ((res C (X.tag 1) (Y.tag 1)).localMap v).Allows (-x) (-y) :=
  scalar_allows hx hy le base ((Aster.buys_move ne).mpr ((Spoke.buys_pos hn hm).mpr g))

/-- Sharp allowance, from nonnegative input depth to nonnegative output depth. -/
lemma scalar_allows_depths (hn : 0 ≤ x) (hm : 0 ≤ y)
    (g : Guards (ofSeam (Y.star.spoke X.star.root).seam.transpose)
      (ofX (y • Pole.atBase v)) (x • Pole.atBase v)) :
    ((res C (X.tag 1) (Y.tag 1)).localMap v).Allows x y := by
  simpa only [neg_neg] using
    scalar_allows hx hy le base ((Aster.buys_move ne).mpr ((Spoke.buys_neg hn hm).mpr g))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
