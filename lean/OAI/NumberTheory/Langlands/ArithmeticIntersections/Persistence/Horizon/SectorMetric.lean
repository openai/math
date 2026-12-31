module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon.SectorState
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.LMS.Disintegration.Geometry
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorAverage
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-! # More metric formulas on sector restrictions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon
open Arith EN _root_.Filter _root_.MeasureTheory

variable {K : LabelKit} {R : Arith} [HaveSys] {u v : R.Place}
    {F : Regs K.groupoid R} (D : Horizon u F) {A B : Lab K}

def partLon (v : R.Place) (x : State D.loc A) : ℝ :=
  pairing (D.part v x) (D.part v (anchor _ A 1))

variable [SystemGrouping R] (g : v.SectorOf u)

include g in
lemma part_zero : D.part v (0 : State D.loc A) = 0 := by
  rw [part,Print.map_zero,g.system.res_zero]

namespace Valid

open Langlands

variable [GroupingEval R] {D} (h : D.Valid)
include h g

lemma part_interp (x y : State D.loc A) (t : ℝ) :
    D.part v (interp x y t) = interp (D.part v x) (D.part v y) t := by
  rw [v.sections.eq_iff_rep]
  filter_upwards [h.sector_layers g x, h.sector_layers g y, h.sector_layers g (interp x y t),
      g.ae_expand (h.layer_interp x y t), v.sections.rep_interp (D.part v x) (D.part v y) t]
    with e a b c d f
  rw [f,c,d,a,b,Print.map_interp]
  exact ((g.port e).isometry _).interp ..

lemma length (x : State D.loc A) :
    LMS.Average v.law (D.partLon v x) (fun e => lon (D.layer (e.expand u) x)) := by
  rw [partLon,pairing, ← D.part_zero (A := A) g]
  refine ((((h.dist_sector g x 0).add (h.dist_sector g (anchor _ A 1) 0)).sub
    (h.dist_sector g x (anchor _ A 1))).div_const _).congr (Eventually.of_forall fun e => ?_)
  dsimp only [anchor]
  rw [h.layer (h.good.reg_zero _), h.layer (h.good.reg_warm _ (h.good.reg_zero _)),
    h.good.eval_warm _ _ (h.good.reg_zero _),h.good.eval_zero]
  exact (pairing_anchor _ 1).trans (one_mul _)

lemma dist_part_warm {q : ℝ} (hq : ∀ e, (D.fiber e).rate A = q)
    (x y : State D.loc A) (t : ℝ) :
    dist (D.part v (warm x t)) (D.part v y) ^ 2 =
      dist (D.part v x) (D.part v y) ^ 2 +
      2*t*(D.partLon v x - D.partLon v y) + t^2*q := by
  apply (h.dist_sector g ..).eq
    (((h.dist_sector g x y).add (((h.length g x).sub (h.length g y)).const_mul _)).add (.const _))
  filter_upwards [g.ae_expand (h.layer_warm x t)] with e a
  rw [a,dist_warm_sq,hq]

lemma dist_part_tens (x x' : State D.loc A) (y y' : State D.loc B) :
    dist (D.part v (x ⊗ₑ y)) (D.part v (x' ⊗ₑ y')) ^ 2 =
      dist (D.part v x) (D.part v x') ^ 2 + dist (D.part v y) (D.part v y') ^ 2 := by
  apply (h.dist_sector g ..).eq ((h.dist_sector g x x').add (h.dist_sector g y y'))
  filter_upwards [g.ae_expand (h.layer_tens x y), g.ae_expand (h.layer_tens x' y')] with e a b
  rw [a,b,dist_tens_sq]

end Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon
