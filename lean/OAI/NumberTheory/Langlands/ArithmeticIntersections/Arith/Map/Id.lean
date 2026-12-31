module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.AFBasic

/-! # Identity extension -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

namespace Map

variable (R : Arith)

@[instance_reducible]
def id : Map R R where
  c := AF.id _
  g := AF.id _
  fiber := AI.refl _
  exactC := fun _ _ _ _ _ h => h
  exactG := fun _ _ _ _ _ h => h
  isBundle := fun {_} h => h
  tc := (TFun.id _).monoidal
  tg := (TFun.id _).monoidal
  fiber_mul X Y := by
    change _ ≫ₐ R.η.map (aid _) ≫ₐ aid _ =
      aid _ ⊗ₐ aid _ ≫ₐ aid _ ≫ₐ (R.ηT.mul X Y).hom
    rw [R.η.map_aid, Mor.seq_aid, Mor.seq_aid, tMap_aid, Mor.aid_seq, Mor.aid_seq]
    rfl
  fiber_unit := by
    change _ ≫ₐ R.η.map (aid _) ≫ₐ aid _ = aid _ ≫ₐ R.ηT.unit.hom
    rw [R.η.map_aid, Mor.seq_aid, Mor.seq_aid, Mor.aid_seq]
  rank_eq _ := rfl
  deg_eq _ := rfl

variable {R}

theorem id_bundle_iso (A : R.Bundle) : ((id R).bundle A).iso = A.iso :=
  IsoA.ext (Mor.aid_seq _)

theorem id_bundle (A : R.Bundle) : (id R).bundle A = A :=
  congrArg (fun i => Bundle.mk A.obj A.gen i A.isBundle) (id_bundle_iso A)

variable (R) in
theorem id_strong : (id R).Strong := by
  intro A J x
  calc
    _ = A.tiltSup (J.map fun p => (p.1, (AF.id _).sub p.2)) x :=
      congrArg (fun i => (Bundle.mk A.obj A.gen i A.isBundle).tiltSup _ x) (id_bundle_iso A)
    _ = _ := by simp

end Map
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
