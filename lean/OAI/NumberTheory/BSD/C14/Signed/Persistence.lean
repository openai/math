module

public import OAI.NumberTheory.BSD.C14.Signed.Binary
public import OAI.NumberTheory.BSD.Cat.Link
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal

/-!
# Persistence of binary systems
-/

public section
namespace OAI.NumberTheory.BSD.Binary
open ShaFiniteness Stage

/-- Persistence under limits. -/
abbrev UnderLimits : Prop :=
  ∀ {ι : Type*} {C : ι → Stage} {D : Stage}
      [∀ i, (C i).Tensor] [∀ i, (C i).TensorFlat] [∀ i, (C i).TensorVol] [∀ i, (C i).Full]
      [D.Tensor] [D.TensorFlat] [D.TensorVol] [D.Full]
      {P : Transport C D} [P.Exact] [P.Monoidal]
      {u : Ultrafilter ι},
    P.Limit u →
    (∀ X : ∀ i, (C i).Obj, (∀ i, (X i).vol = 1) → P.adm X) →
    (∀ i, Nonempty (Binary (C i))) →
    Nonempty (Binary D)

/-- Persistence under passage to ultralimits (without requiring cuts to lift),
and under extensions. -/
class Persistence : Prop where
  ultra : UnderLimits.{0}
  ultra1 : UnderLimits.{1}
  map {C D : Stage}
      [C.Tensor] [C.TensorFlat] [C.TensorVol] [C.Full]
      [D.Tensor] [D.TensorFlat] [D.TensorVol] [D.Full]
      (F : AddFun C D) [F.Exact] [F.Vol] [F.Monoidal] :
    Nonempty (Binary C) → Nonempty (Binary D)

end OAI.NumberTheory.BSD.Binary
