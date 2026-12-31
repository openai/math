module

public import OAI.NumberTheory.Langlands.DG.Cell.Test
public import OAI.NumberTheory.Langlands.DG.ShiftH

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Cell

open CategoryTheory

variable {C : DGCat} {D : DGCat} (F : Strict C D)
  {X : C.Obj} {W : D.Obj}

def Unit (v : W ⟶ F.obj X) : Prop :=
  ∀ Y, Function.Bijective (fun f : X ⟶ Y => v ≫ F.h.map f)
def Counit (v : F.obj X ⟶ W) : Prop :=
  ∀ Y, Function.Bijective (fun f : Y ⟶ X => F.h.map f ≫ v)

theorem unit_quasi [Stable C] {v : D.Z W (F.obj X)} (h : Unit F (D.π v)) (Y) :
    (unitTest F v Y).QuasiIso := by
  intro n
  let s := C.shift Y n
  let t := s.map F
  refine bijective_transfer (s.target X).toEquiv (t.target W).toEquiv ?_ (h s.obj)
  intro x
  obtain ⟨x,rfl⟩ := Ch.π_surjective _ _ x
  let e : n = 0+n := by omega
  let u := s.postCycles X e x
  let y := t.postCycles W e ((unitTest F v Y).cycles n x)
  change D.π y = D.π v ≫ F.h.map (C.π u)
  rw [F.h_map_π,← D.π_zcomp]
  apply congrArg
  apply Subtype.ext
  change D.comp (F.map s.to_) (D.comp (F.map x.1) v.1) =
    D.comp (F.map (C.comp s.to_ x.1)) v.1
  rw [F.map_comp,D.assoc]


theorem counit_quasi [Stable C] {v : D.Z (F.obj X) W} (h : Counit F (D.π v)) (Y) :
    (counitTest F v Y).QuasiIso := by
  intro n
  let s := C.shift Y (-n)
  let t := s.map F
  refine bijective_transfer (s.source X).toEquiv (t.source W).toEquiv ?_ (h s.obj)
  intro x
  obtain ⟨x,rfl⟩ := Ch.π_surjective _ _ x
  let e : 0 = n+ -n := by omega
  let u := s.preCycles X e x
  let y := t.preCycles W e ((counitTest F v Y).cycles n x)
  change D.π y = F.h.map (C.π u) ≫ D.π v
  rw [F.h_map_π,← D.π_zcomp]
  apply congrArg
  apply Subtype.ext
  change D.comp (D.comp v.1 (F.map x.1)) (F.map s.from_) =
    D.comp v.1 (F.map (C.comp x.1 s.from_))
  rw [F.map_comp,D.assoc]

end Cell
end OAI.NumberTheory.Langlands.DG
