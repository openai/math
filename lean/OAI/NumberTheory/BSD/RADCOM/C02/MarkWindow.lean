module
public import OAI.NumberTheory.BSD.RADCOM.C02.Mark
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Cell
public import OAI.NumberTheory.BSD.RADCOM.C02.ExtendGL

/-! Extra laws needed with extra legs: windows and mixing compatibility. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Mark
open OAI.NumberTheory.HeckeWeil.G OAI.NumberTheory.HeckeWeil.AR

variable {F : Frame} {τ : Type} [Copies F]
local notation "𝓡" => frame F τ

/-- Row operations on arrays over one marked register. -/
@[instance_reducible] def looseCell (W : Web 𝓡) [LooseData W] (A : 𝓡) :
    C02.Cell (fun I => W (I ▤ A)) where
  stack K I x := arrayFuse K I A ▷ᵍ lstk K x
  perm I J e x := arrayPerm I J A e ▷ᵍ x
  mix I g x := lmix I g x

/-- Windows in a marked web, arbitrary endpoints. -/
def LooseWindow (W : Web 𝓡) [Lat W] [LooseData W] : Prop :=
  ∀ (A : 𝓡) (x y : W A), x ≤ y →
    (looseCell W A).Win (fun I => lstk I (fun _ => x)) (fun I => lstk I (fun _ => y))

/-- Mixing on outer rows of nested arrays respects fusion. -/
def FuseMix (W : Web 𝓡) [LooseData W] : Prop :=
  ∀ (I J : Slots) (A : 𝓡) (g : I.GLQ) (x : W (I ▤ J ▤ A)),
    arrayFuse I J A ▷ᵍ lmix I g x =
      lmix (I.prod J) (extendGL I J g) (arrayFuse I J A ▷ᵍ x)

end OAI.NumberTheory.BSD.RADCOM.Mark
