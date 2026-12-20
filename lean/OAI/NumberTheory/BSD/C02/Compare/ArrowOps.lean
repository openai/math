module

public import OAI.NumberTheory.BSD.C02.Compare.Arrow
public import OAI.NumberTheory.BSD.C02.Compare.Dilate

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02
open scoped RankCircuits

variable {B : Bench} {A D : Row Time}

namespace Duo
variable (x : Duo B A) (y : Duo B D)
variable (v : B.V) (l : Gear) (t : Time) (L : ℝ)

theorem getLeft_prod :
    (x.prod y).getLeft v l t L = (x.getLeft v l t L).prod (y.getLeft v l t L) :=
  Spit.dilate_prod ..

theorem getLeft_dilate (r : ℝ) :
    (x.dilate r).getLeft v l t L = x.getLeft v l t (r * L) := by
  rw [mul_comm]
  exact Spray.dilate_dilate ..

theorem getLeft_reix (e : Row.Iso A D) :
    (x.reix e).getLeft v l t L = (x.getLeft v l t L).reindex (e t) := rfl

theorem getRight_prod :
    (x.prod y).getRight v l t L = (x.getRight v l t L).prod (y.getRight v l t L) :=
  Spit.dilate_prod ..

theorem getRight_dilate (r : ℝ) :
    (x.dilate r).getRight v l t L = x.getRight v l t (r * L) := by
  rw [mul_comm]
  exact Spray.dilate_dilate ..

theorem getRight_reix (e : Row.Iso A D) :
    (x.reix e).getRight v l t L = (x.getRight v l t L).reindex (e t) := rfl

end Duo

theorem Comb.dilate_spit {K : Type} [CommSemiring K] {S : Slot} (m : Comb K S) (r : ℝ) :
    m.spit.dilate r = (m.dilate r).spit := Spray.dilate_core ..

theorem Comb.dilate_spray {K : Type} [CommSemiring K] {S T : Slot}
    (m : Comb K (S * T)) (r : ℝ) :
    m.spray.dilate r = (m.dilate r).spray := Spray.dilate_core ..

end OAI.NumberTheory.BSD.C02
