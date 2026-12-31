module

public import OAI.NumberTheory.Langlands.DG.Strict.Reflection
public import OAI.NumberTheory.Langlands.DG.DGCat.Shift.ExtShift

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Strict

open CategoryTheory DGCat

variable {C D : DGCat} [Stable C] {F : Strict C D} {X : D.Obj} {Y : C.Obj}

theorem Reflects.extMap {u : X ⟶ F.obj Y} (h : F.Reflects u) (Z : C.Obj) (m) :
    Function.Bijective (fun f : C.Ext Y Z m => (F.extMap f).pre u) := by
  let s := C.shift Z m
  apply bijective_transfer (s.target Y).toEquiv ((s.map F).target X).toEquiv _ (h s.obj)
  intro f
  change (s.map F).target X ((F.extMap f).pre u) = u ≫ F.h.map (s.target Y f)
  rw [Shift.target_pre, ← s.map_target]
  rfl

theorem Coreflects.extMap {u : F.obj Y ⟶ X} (h : F.Coreflects u) (Z : C.Obj) (m) :
    Function.Bijective (fun f : C.Ext Z Y m => (F.extMap f).post u) := by
  let s := C.shift Z (-m)
  apply bijective_transfer (s.source Y).toEquiv ((s.map F).source X).toEquiv _ (h s.obj)
  intro f
  change (s.map F).source X ((F.extMap f).post u) = F.h.map (s.source Y f) ≫ u
  rw [Shift.source_post, ← s.map_source]
  rfl

end Strict
end OAI.NumberTheory.Langlands.DG
