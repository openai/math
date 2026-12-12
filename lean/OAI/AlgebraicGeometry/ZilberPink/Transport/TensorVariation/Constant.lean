module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.Combination

/-!
Constant veneer.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec

open VariationTuple

def VariationTuple.empty : VariationTuple where
  J := Empty
  t := Empty.elim

namespace TensorPresentation

variable (O : VariationTuple) (n : Type) [Fintype n] [DecidableEq n]

def unit : TensorPresentation O n where
  B := Pairing.unit n
  F _ := FormalFlags.ModuleFlag.jump 0
  tr _ := 1
  shift _ := 1
  continuous_tr := continuous_const
  tr_then _ _ := (mul_one _).symm
  tr_sail _ _ := rfl
  tr_shift _ := (map_one _).symm
  isom _ := by simp [Pairing.Isom]
  flag _ := by rw [map_one, Units.val_one,push_one]
  positive _ := (OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.unit n).positive
  -- DummyTone horizontal, adapted
  horizontal _ _ _ _ :=
    ⟨fun _ => .of_forall fun _ => le_rfl,
      fun _ v hv => ⟨fun _ => v, ⟨analyticAt_const, .of_forall fun _ => hv⟩, rfl,
        fun _ => by simp⟩⟩

lemma unit_hit [Current] (φ s τ) :
    (unit VariationTuple.empty n).Hit φ s τ (Smooth.unit n) :=
  ⟨fun j => Empty.elim j,Smooth.ext rfl rfl (map_one _).symm⟩

lemma bright_unit : (unit VariationTuple.empty n).CenteredVariation (Fintype.card n + 1) where
  center j := Empty.elim j
  geometry j := Empty.elim j
  factors := by rw [← Nat.card_eq_fintype_card]; simp [VariationTuple.empty]
  width := Nat.zero_le _
  rank := Nat.le_succ _
  matrix := by
    refine ⟨1, by simp, ?_, fun j =>
      ⟨(1:Matrix n n ℤ).col j,1,⟨?_,?_⟩, (drive_one _).mono (by omega), by simp⟩⟩
    · intro i j; rw [one_apply]; split <;> simp
    · refine ⟨_,_,_,OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.unit n,(one_mulVec _).symm,by simp,?_⟩
      intro i; simp [one_apply]; split <;> simp
    · exact fun _ => one_mulVec _

end TensorPresentation

instance : Nonempty VariationTuple := ⟨VariationTuple.empty⟩
instance {O : VariationTuple} {n : Type} [DecidableEq n] [Fintype n] : Nonempty (TensorPresentation O n) :=
  ⟨TensorPresentation.unit O n⟩

end OAI.AlgebraicGeometry.ZilberPink.Transport
