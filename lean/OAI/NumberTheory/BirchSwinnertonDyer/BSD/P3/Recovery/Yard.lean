module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Flood

/-! Rectangle-endpoint regularity predicate shared between scheduler and lifting. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars Raw P2 P4 _root_.CategoryTheory CategoryTheory Limits SharedCat FM

open scoped NNReal
variable {C : Context} {B : Block C} {D : Sheet C} {F : Level} {M : FAb} {v : Place ℚ}

open Block.Menu

def Fits (z : LocalReadings B D M F v) (p : Window) (t : ℝ≥0) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → ∀ γ, Deep 0
    (grow (B.le_widen D v (pair i j t)) (z i j γ (w:=p) short_local))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
