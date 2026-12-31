module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Mark.Refraction

/-!
# Unitor and beam
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open Press DG.Brand
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} (W : Stock K S)
  (e : Stock.Tandem S) {V X Y Z : K}
set_option backward.isDefEq.lazyProjDelta false

lemma neutral_combo {i : IsoA X Y} {j : IsoA Y Z} {k : IsoA X Z}
    (h : i.hom ≫ₐ j.hom = k.hom) : neutral W i * neutral W j = neutral W k := by
  rw [neutral,neutral,neutral,← sig_trans]
  apply congrArg; ext
  exact (print_seq W (W.F.map i.hom) (W.F.map j.hom)).symm.trans
    (congrArg (printWire W) ((W.F.map_seq ..).symm.trans (congrArg W.F.map h)))

lemma neutral_symm (i : IsoA X Y) : neutral W i.symm = (neutral W i)⁻¹ := by
  rw [neutral,neutral, ← sig_symm]
  apply congrArg; ext
  rfl

abbrev up (X) := neutral W (tLUnit X).symm
abbrev over (Z X) := neutral W ((tRUnit Z).tensor (.refl X))

variable [Db.Law] [W.Sound]


lemma bulb_unit (Z Y u) :
    over W Z Y * lumen W e Z Y (up W Y * u) =
      bulb W e Z (tUnit _) Y u := by
  let i := (IsoA.refl Z).tensor (tLUnit Y)
  have tick : (ray W e Z).map (W.F.map (tLUnit Y).hom) = W.F.map i.hom := by
    change W.join e (aid (W.F Z)) _ = _
    rw [← W.F.map_aid,W.join_passive];rfl
  have h : neutral W i * band W e Z Y =
      band W e Z _ * push (beacon W e Z) (neutral W (tLUnit Y)) :=
    (mark (beam W e Z)).neutralize _ _ tick
  have r : over W Z Y = neutral W (tAssoc ..) * neutral W i :=
    (neutral_combo W (tTriangle Z Y)).symm
  rw [bulb,lumen,lumen,r,mul_assoc,← mul_assoc (neutral W i),h,
    mul_assoc (band W e Z _), ← map_mul, up,neutral_symm,mul_inv_cancel_left]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
