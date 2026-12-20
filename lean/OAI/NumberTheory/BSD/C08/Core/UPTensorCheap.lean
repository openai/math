module

public import OAI.NumberTheory.BSD.C08.Core.UPTensor
public import OAI.NumberTheory.BSD.C08.Core.UPDegree
public import OAI.NumberTheory.BSD.Cat.Neutral.Closure
import OAI.NumberTheory.BSD.C03.Grid.Basic

/-! Cheap cuts are closed under the tensor operations. -/

public section

open Filter Topology OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Bundle.UP

variable [UPRelax] {A : AC} [A.Tensor] {B D : A.Bundle} {x : B.UP} {y : D.UP}

theorem Good.box_price (hx : x.Good) (hy : y.Good) :
    ((B.upRect D).box x y).Good ∧
    x.price * len y + len x * y.price ≤ ((B.upRect D).box x y).price := by
  obtain ⟨X, hX⟩ := hx.recover
  obtain ⟨Y, hY⟩ := hy.recover
  obtain rfl := hX.up
  obtain rfl := hY.up
  rw [← up_tens]
  apply (B ⊗ᵦ D).price_limit
    ((hX.tends.mul (D.up_len Y)).add ((B.up_len X).mul hY.tends))
  exact .of_forall fun n => ⟨(hX.all_good n).tens (hY.all_good n),
    (B.price_tens D (hX.all_good n) (hY.all_good n)).ge⟩

theorem Good.box (hx : x.Good) (hy : y.Good) : ((B.upRect D).box x y).Good :=
  (hx.box_price hy).1

variable [A.Ntensor]

theorem Cheap.box (hx : x.Cheap) (hy : y.Cheap) (hB : B.Neutral) (hD : D.Neutral) :
    ((B.upRect D).box x y).Cheap := by
  apply (cheap_iff' (hB.tens hD)).mpr
  simpa only [hx.price_eq, hy.price_eq, zero_mul, mul_zero, add_zero]
    using hx.good.box_price hy.good

theorem Cheap.left (hx : x.Cheap) (hB : B.Neutral) (hD : D.Neutral) :
    ((B.upRect D).left x).Cheap := by
  rw [← Rect.box_top_right]
  exact hx.box (cheap_top hD) hB hD

theorem Cheap.right (hy : y.Cheap) (hB : B.Neutral) (hD : D.Neutral) :
    ((B.upRect D).right y).Cheap := by
  rw [← Rect.box_top_left]
  exact (cheap_top hB).box hy hB hD

theorem Cheap.cross (hx : x.Cheap) (hy : y.Cheap) (hB : B.Neutral) (hD : D.Neutral) :
    ((B.upRect D).cross x y).Cheap :=
  (hx.left hB hD).sup (hy.right hB hD) (hB.tens hD)

end OAI.NumberTheory.BSD.AC.Bundle.UP
