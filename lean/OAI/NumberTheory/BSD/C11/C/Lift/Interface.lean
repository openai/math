module

public import OAI.NumberTheory.BSD.C11.C.Lift.TransverseRep
public import OAI.NumberTheory.BSD.C11.C.Lift.Restriction

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness Stage AG AuxGeom

section
variable {ι : Type} [Fintype ι] {G : Stage} [G.Full] {P : Palette G}
  {F : LexMod (powChart (ι × Fin 2)) G}

structure CutLifting (D : QChart (ι × Fin 2) P) (A : F.Rep D.domain) : Prop where
  /-- Extend a cut preserved in two directions. -/
  extend (L) (Y : (F.sec L).Cut) (u v : Fin 2 → ℤ)
    (huv : IsUnit (u 0 * v 1 - u 1 * v 0))
    (hu : ∀ i, PreservesDir F L Y (oneRow i u))
    (hv : ∀ i, PreservesDir F L Y (oneRow i v)) :
    ∃ X : F.Cut, X.sec L = Y
  /-- All global cuts preserved in every primitive direction. -/
  preserves (X : F.Cut) (L) (i : ι) (w) (hw : Prim w) :
    PreservesDir F L (X.sec L) (oneRow i w)
  /-- Restriction to a subobject. -/
  sub (X : F.Cut) (hr : A.Reg X) : TransverseRep D.win (A.sub X hr)
  /-- Passage to quotient. -/
  quot (X : F.Cut) (hr : A.Reg X) (he : X.Exact) : TransverseRep D.win (A.quot X hr he)
end

class TransverseLift : Prop where
  /-- Main transverse lifting theorem. -/
  lift {ι : Type} [Fintype ι] [Nonempty ι] {G : Stage} [G.Full] {P : Palette G}
      (D : QChart (ι × Fin 2) P) (F : LexMod (powChart (ι × Fin 2)) G)
      (L) (b : D.Win (F.sec L)) (h : LiftsAt D.win F L b) :
    ∃ A : F.Rep D.domain, TransverseRep D.win A ∧ A.sec L = b
  cuts {ι : Type} [Fintype ι] [Nonempty ι] {G : Stage} [G.Full] {P : Palette G}
      {D : QChart (ι × Fin 2) P} {F : LexMod (powChart (ι × Fin 2)) G}
      {A : F.Rep D.domain} (h : TransverseRep D.win A) :
    CutLifting D A

lemma TransverseRep.cuts [TransverseLift]
    {ι : Type} [Fintype ι] [Nonempty ι] {G : Stage} [G.Full] {P : Palette G}
    {D : QChart (ι × Fin 2) P} {F : LexMod (powChart (ι × Fin 2)) G}
    {A : F.Rep D.domain} (h : TransverseRep D.win A) : CutLifting D A :=
  TransverseLift.cuts h

end OAI.NumberTheory.BSD.C11
