module

public import OAI.NumberTheory.BSD.C11.H.Final.Folios
public import OAI.NumberTheory.BSD.C11.H.Spect.Script
public import OAI.NumberTheory.BSD.C11.A.Twin.Defs
public import OAI.NumberTheory.BSD.C12.Recover.Realization

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BSD.C11

class Ship : Prop where
  ship {a : ℕ} (ha : 0 < a) {G : PhaseGroup} {D : Deck G} {I : Type} {E : D.Shop I}
    (split : E.old.MapsSplit (Rot a))
    {Y : E.M.Obj} (hy : Y.vol = 1)
    {S : Script Y (Fin 2)} (hw : S.Warps) (hs : S.Spect)
    {T : Twins true E (Fin 2) Y} (t : T.Final S)
    {F : Folios S} (good : F.Good E.kM.toScalars) (bright : F.Bright a) :
    Nonempty (C12.Recover.Realization E.toScreen a)

end OAI.NumberTheory.BSD.C11
