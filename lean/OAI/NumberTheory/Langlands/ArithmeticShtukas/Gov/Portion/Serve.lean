module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Ration
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tandem
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Calories

/-!
# Ration as caloric formula

Adapter to the length-units consumers. No resizing cost: the
`machine` and `lamp` there don't see the choice of layout.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov

open scoped Ac
open LatticeModifications Supply Cuisine

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {W : Type} {L : Ac.{0}} [Tensor L]
  {R : Gov g W L}
  {I : Type} {U : UFrame I} {m : (R.script.theme I).Records}
  {f : Face} {X : Col → g.clock.Color}

public lemma Portion.calories (p : R.Portion U m f X) :
    Calories (m.station U f) ((R.years I).lamp m) (R.ration f X) :=
  .of_positive p.correct rfl R.year.lamp.eye.scale_pos tendsto_const_nhds
    (fun _ => p.pos) (fun _ _ => rfl)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov
