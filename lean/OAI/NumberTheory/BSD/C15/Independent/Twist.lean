module
public import OAI.NumberTheory.BSD.C14.Dual.Basic
public import OAI.NumberTheory.BSD.C03.Coord.Twist
import OAI.NumberTheory.BSD.C14.Dual.Sat

/-!
# Twisting costs (coordinate budgets)
-/

public section
open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.AC

variable {A : AC} [A.Tensor] {Ω : Amb}
variable (c : A.Coord Ω) (d : Lit.Budget Ω) (B : A.Bundle)

namespace Coord

@[simp] theorem dgood_tw (X : B.DCut) : (c.tw d B).DGood X ↔ B.DGood X :=
  c.good_tw d B (ofDual X)

theorem fee_tw {X : B.DCut} (h : B.DGood X) :
    (c.tw d B).fee X = d.degree * len X + B.fee X := by
  rw [Bundle.fee, Bundle.fee, c.mass_tw, c.price_tw d B h.good, Bundle.rank,
      Obj.DCut.len_def]
  ring

theorem cost_tw (X : B.DCut) :
    (c.tw d B).cost X = ↑(d.degree * len X) + B.cost X := by
  by_cases h : B.DGood X
  · rw [((c.dgood_tw d B X).mpr h).cost_eq, c.fee_tw d B h, h.cost_eq,
      WithTop.coe_add]
  · rw [((c.tw d B).cost_eq_top X).mpr (mt (c.dgood_tw d B X).mp h),
      (B.cost_eq_top X).mpr h, WithTop.add_top]

end Coord

namespace Bundle

variable {c d B} {D : A.Bundle} {X : B.DCut} {Y : D.DCut} {f : B.fiber ⟶ₒ D.fiber}

theorem DGood.dmap_tw (h : D.DGood Y) (hf : B.Integral (c.tw d D) f) :
    B.DGood (f.dmap Y) :=
  ((c.dgood_tw d D Y).mpr h).dmap hf.lift

theorem DGood.dcomap_tw (h : B.DGood X) (hf : B.Integral (c.tw d D) f) :
    D.DGood (f.dcomap X) :=
  (c.dgood_tw d D _).mp (h.dcomap hf.lift)

end Bundle
end OAI.NumberTheory.BSD.AC
