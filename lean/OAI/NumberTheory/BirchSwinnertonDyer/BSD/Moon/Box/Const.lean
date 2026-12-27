module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LisseCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Gen

/-!
# Constant boxes live
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon.Box
open Plate

variable {X : Land} {x y : X.Pt}

theorem fly_const (M : DG) (b : M.BddBelow) (t : Jet x y) :
    (const X M b).fly t = M.id := by
  ext m
  exact fly_gl (const.gl b (𝟙 X) m) t

theorem lives_const (X : Land) (M : DG) (b : M.BddBelow) :
    (const X M b).Lives := by
  intro x y t
  rw [fly_const]
  exact Function.bijective_id

theorem fly_constant (T : Type) [AddCommGroup T] (t : Jet x y) :
    (constant X T).fly t = (DG.single T).id :=
  fly_const ..

theorem lives_constant (X : Land) (T : Type) [AddCommGroup T] :
    (constant X T).Lives :=
  lives_const X _ _

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
