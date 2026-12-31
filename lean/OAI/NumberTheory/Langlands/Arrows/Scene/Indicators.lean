module

public import OAI.NumberTheory.Langlands.Arrows.Scene.Lens
public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.BTLamp
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Generic indicator realization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Arrows.Scene

variable {C : Ac.{0}} (S : Scene C)

/-- Realization of generic indicators. -/
structure Indicators where
  /-- Realizing category. -/
  D : Ac.{0}
  [abel : Abel D]
  [measured : Measured D]
  [complete : LengthComplete D]
  gen : AF C D
  dense : gen.SubquotDense
  lens : S.Lens gen 0 1
  range_read (X) : Set.range (lens.read (X := X)) =
    {x | 0 ≤ x ∧ x ≤ S.anchor X 1 ∧ dist x 0 ^ 2 = rk x}
  range_read_lamp (X) : Set.range (lens.read (X := X)) = {x | IsLamp x}

attribute [instance] Indicators.abel Indicators.measured Indicators.complete

/-- Indicator realization theorem. -/
class IndicatorTheorem : Prop where
  realize {C : Ac.{0}} (S : Scene C) [S.IsCone] : Nonempty S.Indicators

/-- A fixed realization per generic scene. -/
def indicators [S.IsCone] [IndicatorTheorem] : S.Indicators :=
  Classical.choice (IndicatorTheorem.realize S)

namespace Indicators
variable {S} (I : S.Indicators) {X : C}

theorem isLamp (u : Sb (I.gen X)) : IsLamp (I.lens.read u) := by
  show I.lens.read u ∈ {x | IsLamp x}
  rw [← I.range_read_lamp]
  exact Set.mem_range_self u

theorem rk_read (u : Sb (I.gen X)) : rk (I.lens.read u) = (len I.D).sb u := by
  rw [I.lens.len_sb, zero_mul, sub_zero]

theorem len_gen (X) : len I.D (I.gen X) = BT.mass (S.P X) := by
  rw [← (len I.D).sb_top, ← I.rk_read, I.lens.read_top, anchor, rk_shift, S.rk_zero]
  simp

/-- Subobjects are exactly lamps. -/
def lamp (X) : Sb (I.gen X) ≃o Lamp (S.P X) where
  toEquiv := Equiv.ofBijective
    (fun u => ⟨I.lens.read u, I.isLamp u⟩)
    ⟨fun _ _ h => I.lens.read_injective (congrArg Lamp.val h), fun x => by
      obtain ⟨u, hu⟩ : x.val ∈ Set.range I.lens.read := by
        rw [I.range_read_lamp]; exact x.isLamp
      exact ⟨u, Lamp.ext hu⟩⟩
  map_rel_iff' := I.lens.read_le_read

@[simp] theorem lamp_val (u : Sb (I.gen X)) : (I.lamp X u).val = I.lens.read u := rfl

@[simp] theorem read_symm_lamp (x : Lamp (S.P X)) :
    I.lens.read ((I.lamp X).symm x) = x.val := by
  rw [← lamp_val, OrderIso.apply_symm_apply]

theorem rk_lamp [LampOK (S.P X)] (u : Sb (I.gen X)) :
    rk (I.lamp X u) = (len I.D).sb u := by
  rw [Lamp.rk_eq, lamp_val, S.rk_zero, sub_zero, rk_read]

end Indicators
end OAI.NumberTheory.Langlands.Arrows.Scene
