module

public import OAI.NumberTheory.Langlands.ExtensionRowFun
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scale

/-!
# Canonical row functor to rescaled bundles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable (R : Arith) (c : {x : ℝ // 0 < x})

@[instance_reducible] def scaleRowsT : TFun R.B (R.scale c).B where
  toAF := ⟨fun A => Bundle.scale A c, fun f => f,
    by intros; rfl, by intros; rfl, by intros; rfl⟩
  mul _ _ := .refl _
  unit := .refl _
  mul_nat f g := (TFun.id R.B).mul_nat f g
  assoc X Y Z := (TFun.id R.B).assoc X Y Z
  braid X Y := (TFun.id R.B).braid X Y
  lunit X := (TFun.id R.B).lunit X
  runit X := (TFun.id R.B).runit X

@[instance_reducible] def scaleRow : RowFun R.B (R.scale c).B :=
  (R.scaleRowsT c).toBundleR fun _ => rfl

theorem scaleRow_sumIso {A B : Row R.B} (k : A.Same B) :
    (R.scaleRow c).sumIso k = Row.Iso.refl _ := by
  exact RowFun.id_sumIso ((R.scaleRow c).same k)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
