module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.SeqRank
import OAI.NumberTheory.Langlands.EquivBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

/-!
# The singleton limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

/-- One-point ultrafilter. -/
def pointFrame : UFrame Unit := ⟨pure ()⟩

namespace OnePoint

variable (R : Arith) [Coherent R]

theorem ui (A : Unit → R.Bundle) : UI pointFrame A :=
  UI.const pointFrame (A ())

theorem closed : UIClosed pointFrame (fun _ => R) where
  zero := ui R _
  unit := ui R _
  bip _ _ := ui R _
  tensor _ _ := ui R _

@[instance_reducible]
def data : ALimData pointFrame (fun _ => R) (Map.id R) where
  closed := closed R
  g := (pointFrame.seqSub _).preT (Ac.evalT _ ())
  b := (closed R).sub.preT (Ac.evalT _ ())
  fiber := {
    app _ := .refl _
    natural _ := (Mor.seq_aid _).trans (Mor.aid_seq _).symm
    mul X Y := by
      change (aid _ ≫ₐ (aid _ ≫ₐ R.gen.map (aid ((X.1 ()) ⊗ₒ (Y.1 ()))))) ≫ₐ aid _ =
        aid _ ⊗ₐ aid _ ≫ₐ (aid _ ≫ₐ aid _)
      simp
      rfl
    unit := by
      change (aid _ ≫ₐ (aid _ ≫ₐ R.gen.map (aid (tUnit R.B)))) ≫ₐ aid _ =
        aid _ ≫ₐ aid _
      simp
  }

theorem gCut (P : GSeq pointFrame (fun _ => R)) (X) :
    (data R).gCut P X = X () :=
  pointFrame.sub_seqCut P X ()

theorem wideCut {A : Unit → R.Bundle} (u : UI pointFrame A) (X) :
    (data R).wideCut u X = X () :=
  (Mor.aid_pull _).trans (gCut R _ _)

theorem tendsto_d {A : Unit → R.Bundle} (u : UI pointFrame A) (Y : (A ()).Cut) :
    Tendsto (fun i => (A i).d Y) pointFrame.f
      (𝓝 (((Map.id R).bundle ((data R).bundle u)).d Y)) := by
  have h : (((Map.id R).bundle ((data R).bundle u)).d Y) = (A ()).d Y :=
    congrArg (fun e => ({ A () with iso := e } : R.Bundle).d Y) (Map.id_bundle_iso (A ()))
  rw [h]
  exact tendsto_const_nhds

end OnePoint

@[instance_reducible]
def onePoint (R : Arith) [Coherent R] :
    ALim pointFrame (fun _ => R) (Map.id R) where
  toALimData := OnePoint.data R
  reg_src _ := reg_of_coherent R
  reg := reg_of_coherent R
  reg_wide := reg_of_coherent R
  exact := by exact pointFrame.seqEval_exact ()
  rank _ := tendsto_const_nhds
  eso P := ⟨⟨fun _ => P,_,.of_forall fun _ => le_rfl⟩,⟨.refl _⟩⟩
  cuts P Y := ⟨fun _ => Y, OnePoint.gCut R P _⟩
  strong := Map.id_strong R
  same := by exact AF.IsEquiv.id _
  deg _ := tendsto_const_nhds
  upper u X _ h := by
    rw [OnePoint.wideCut]
    exact (tendsto_nhds_unique h (OnePoint.tendsto_d R u (X ()))).le
  lower u Y := ⟨fun _ => Y, OnePoint.wideCut R u _, OnePoint.tendsto_d R u Y⟩
  cover A := ⟨⟨fun _ => A, OnePoint.ui R _⟩, ⟨.refl _⟩⟩

namespace Map

variable {R S : Arith} [Coherent R] (m : Map R S) (h : m.Strong) (reg : S.Reg)

/-- A strong map as a singleton passage. -/
@[instance_reducible]
def pass (m : Map R S) (h : m.Strong) (reg : S.Reg) :
    Passage pointFrame (fun _ => R) S :=
  R.onePoint.passAlong m h reg

@[instance_reducible]
def diagonal : Diagonal (m.pass h reg) m where
  strong := h
  bridge A := (m.pass h reg).bridge (OnePoint.ui R (fun _ => A))
  cut A X := by
    refine ⟨X, (AF.id_sub X).trans
      (OnePoint.wideCut R (OnePoint.ui R (fun _ => A)) (fun _ => X)).symm, ?_⟩
    change ((m.bundle A).map (m.bundle A) (aid _)).push (m.g.sub X) = m.g.sub X
    rw [Bundle.map_aid,Mor.aid_push]
  mor A B f := by
    change aid _ ≫ₐ m.c.map f ≫ₐ aid _ = _
    simp
  tensor A B := by
    apply Bridge.ext
    change aid _ =
      ((m.c.map (aid (A.obj ⊗ₒ B.obj)) ≫ₐ (m.tc.mul A.obj B.obj).inv) ≫ₐ
        aid _ ⊗ₐ aid _) ≫ₐ (m.tc.mul A.obj B.obj).hom
    simp
  unit := by
    apply Bridge.ext
    change aid _ = (m.c.map (aid (tUnit R.C)) ≫ₐ m.tc.unit.inv) ≫ₐ m.tc.unit.hom
    simp

end Map
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
