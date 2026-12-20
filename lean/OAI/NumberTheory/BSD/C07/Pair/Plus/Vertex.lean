module

public import OAI.NumberTheory.BSD.C04.RF.Stage
public import OAI.NumberTheory.BSD.C12.BLex.Defs

/-!
# Evaluating RF-valued section functors

Composition with vertex projection.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.BSD.AG

namespace OAI.NumberTheory.BSD.LexMod

variable {S : LexChart} {A : AC} [A.Tensor] [A.RFExact]
  {pr : Set Nat.Primes} {V : PlaceEnv A pr}

variable (F : LexMod S (rfStage V)) (r : RV)

@[implicit_reducible]
def rfVertex : BLex S A where
  over := F.push (rfC V r)
  gen := F.push (rfG V r)
  link := {
    app U := ((F.obj U).rf.obj r).link.iso
    naturality U W f := (AddFun.Link.relHom_iff _ _).mp ((F.map U W f).rf.app r).comm
  }
  free U := ((F.obj U).rf.obj r).free

@[acproj] theorem rfVertex_over : (F.rfVertex r).over = F.push (rfC V r) := rfl
@[acproj] theorem rfVertex_gen : (F.rfVertex r).gen = F.push (rfG V r) := rfl

theorem rfVertex_obj (U : S.Obj) :
    (F.rfVertex r).obj U = (F.obj U).rf.obj r := rfl

theorem rfVertex_map (U W : S.Obj) (f : U.vb ⟶ᵥ W.vb) :
    (F.rfVertex r).map U W f = (F.map U W f).rf.app r := rfl

end OAI.NumberTheory.BSD.LexMod
