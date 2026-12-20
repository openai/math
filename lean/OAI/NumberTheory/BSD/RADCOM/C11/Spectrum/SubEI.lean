module

public import OAI.NumberTheory.BSD.RADCOM.C11.World.Plane
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeDefs

/-!
# Energy inheritance on neutral pieces

On a tight subframe of a column of a centered plane in the free completion,
if total degree is zero then the energy inequality descends (with Euler zero).
Used in the tree argument for the Gram rank bound.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C11

class PlaneSubEI : Prop where
  ei {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Tensor] [C.Rectangle] [C.Linear KB]
    {W : C.Ob} {β : Beta} {w : Plane β W} (hw : w.Valid)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {q : I → UQuat}
    {A : (W.word I).columnShell.Free}
    {B : (W.word I).Col} {f : C.Arr}
    (tight : ((w.phase q).free.map (1 : β.Form (I × Fin 2)).dot).Tight A
      ((W.word I).columnShell.embed B) f)
    (mono : f.Mono)
    (zero : (w.phase q).free.d A = 0) :
    ((w.phase q).free.lat A).EIGood 0

end OAI.NumberTheory.BSD.RADCOM.C11
