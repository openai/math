module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Breeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinLane
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Padding
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lanes

/-!
# Division gauges from the geometry (API)
-/
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open BSD.Bound

variable {I : Type} {u v : I → ℝ}

lemma Slice.Test.Control.constant {ι : Type} {p : P3.Stars.Aster ι Unit → Prop}
    (a : Slice.Test p) (u v : I → ℝ) : Control u v (fun _ => a) :=
  .of_leaf (.const ..) (.of_palette ((Finset.finite_toSet a.face).image a.wind)
    (fun x => ⟨x.2.val,x.2.property.1,rfl⟩))

namespace Context

lemma breeze_buoy (C : Context) (Y : Primary)
    {a : I → C.Coast} (ha : Slice.Test.Control u v a) (mv : Poly u v) :
    Shore.Breeze u (fun i => (C.buoy Y (a i)).toShore) := by
  exact (ha.buoy_seaworthy mv (fixed:=False) (fun e => e.elim) Y).breeze

lemma breezy_buoy (C : Context) (Y : Primary) (a : C.Coast) :
    Shore.Breezy (C.buoy Y a).toShore :=
  C.breeze_buoy Y (.constant a _ _) (.refl _)

end Context


namespace Basin

lemma breeze_hub (B : Basin) (D : Design) (Y : Primary) :
    Shore.Breeze (fun n : ℤ => (n : ℝ)) (fun n => (B.hub D Y n).toShore) := by
  exact (B.seaworthy_hub D Y).breeze

lemma breeze_lane (B : Basin) (Y : Primary) :
    Shore.Breeze (fun n : ℤ => (n : ℝ)) (B.lane Y) :=
  B.breeze_hub D₀ Y

lemma breezy_hub (B : Basin) (D : Design) (Y : Primary) (n : ℤ) :
    Shore.Breezy (B.hub D Y n).toShore :=
  (B.breeze_hub D Y).point n

end Basin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
