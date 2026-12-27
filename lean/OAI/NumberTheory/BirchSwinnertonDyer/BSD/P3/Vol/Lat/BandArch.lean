module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Lat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Arithmetic

/-!
# Archimedean realization of rational bands

To match realization from integral bands and from the arithmetic lattices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat
open _root_.CategoryTheory CategoryTheory Log BSD.Depth

variable {P : Probe} [P.Saturated] (W : Lat P)

/-- Static realization of finite bands over the fixed-denominator ring.
Depth zero. -/
def bandArch : Raw W.AQ ⥤ PropCat (Ban ℝ P) :=
  Raw.baseChange W.aqΛ ⋙ RCat.core W.tameΛ .L ⋙ W.visibleΛ.propFunctor

instance : W.bandArch.Additive := by unfold bandArch; infer_instance

theorem bandArch_integral :
    Raw.baseChange W.aAQ ⋙ W.bandArch =
      RCat.core W.tameA .L ⋙ W.visibleA.propFunctor := rfl

lemma bandArch_depth (X) (i) : (W.bandArch.obj X).seq.d i = 0 := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat
