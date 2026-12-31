module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichSlice
public import OAI.NumberTheory.Langlands.EquivDefs

/-! Returning neutrals into the based arithmetic. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable (R : Arith) [R.NeutralTensor]

@[instance_reducible]
def baseNeutrals : TFun R.N R.based.N where
  obj := toBasedN
  map f := f
  map_add _ _ := rfl
  map_aid _ := rfl
  map_seq _ _ := rfl
  mul _ _ := .refl _
  unit := .refl _
  mul_nat f g := (TFun.id R.N).mul_nat f g
  assoc X Y Z := (TFun.id R.N).assoc X Y Z
  braid X Y := (TFun.id R.N).braid X Y
  lunit X := (TFun.id R.N).lunit X
  runit X := (TFun.id R.N).runit X


theorem baseNeutrals_equiv : R.baseNeutrals.toAF.IsEquiv where
  full := fun _ _ f => ⟨f,rfl⟩
  faithful := fun _ _ _ _ h => h
  essSurj Y := by
    let h := (unbase_slice.neutral (R.based.ofN Y)).mpr Y.2
    exact ⟨h.inN,⟨⟨aid Y,aid Y,Mor.aid_seq (aid Y),Mor.aid_seq (aid Y)⟩⟩⟩

theorem baseNeutrals_scales : R.baseNeutrals.toAF.Scales 1 where
  exact := fun _ _ _ _ _ h => ⟨h.monic,h.exact,h.epic⟩
  len_mul _ := (one_mul _).symm
  nonneg := zero_le_one

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
