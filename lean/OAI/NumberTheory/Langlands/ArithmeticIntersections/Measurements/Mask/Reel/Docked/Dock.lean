module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Reel.Projection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Reel.Loom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Roof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Canvas.Print

/-!
The canvas is ready; and printing is the sensor goal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Reel

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {rte : Wind.Route} {D : Stage p N (.fixed L)}
variable {X : Reel r t a rte D.c} {w : World D} {B : ℝ}

open World
variable [Engine] [Nontrivial N] [ProfileAPI]

lemma Docked.ready (h : X.Docked w B) : X.page.Ready X.hr a B w where
  z i := (h.rails_z i).compact
  gz i := by rw [h.project]; exact grade_proj (h.filed.floor X.hr i)
  u i s j := (h.rails_u i s j).compact
  gu i s j := (Val.mean (h.rails_u i s j).val).2
  side i s j := by
    have hu := h.rails_u i s j
    have hm := (Val.mean hu.val).1
    exact (hm.of_left hu.left a (X.hr.lo_ne _)).inf (hm.of_right hu.right a (X.hr.hi_ne _))

lemma Docked.roof (h : X.Docked w B) (i) :
    w.High a (X.page.Z i) r.g := by
  unfold High
  rw [h.project]
  exact .of_forall fun q => (h.filed.roof X.hr i q).proj

lemma Docked.print [Nonempty J] (h : X.Docked w B) :
    X.page.Print r a w ↔ Goal r t a w := by
  rw [Goal,and_iff_right h.filed]
  exact Canvas.print_iff_trunc h.project (fun i => .of_forall (h.filed.roof X.hr i))
end Reel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
