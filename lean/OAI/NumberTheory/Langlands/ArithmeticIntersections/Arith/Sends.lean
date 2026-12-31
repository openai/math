module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Loc

/-!
# Diagonal bridges on wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

open ArithmeticIntersections


variable {I : Type} {U : UFrame I} {R S : Arith} [R.NeutralTensor]

abbrev Map.targetGrid (m : Map R S) : WireSys R.N :=
  S.wireOver (R.nInclT.seq m.bundleT)

namespace Diagonal

variable {p : Passage U (fun _ => R) S} {m : Map R S}
  (d : Diagonal p m) {X Y : R.N}

abbrev Sends (x : I → R.wires.pred X) (y : m.targetGrid.pred X) : Prop :=
  (d.bridge (R.ofN X)).Cut x y

theorem genMor_N (f : Mor X Y) :
    (d.bridge (R.ofN X)).GenMor (d.bridge (R.ofN Y))
      (fun _ => (R.nInclT.seq R.genT).map f)
      (((R.nInclT.seq m.bundleT).seq S.genT).map f) := by
  have h := (d.bridge (R.ofN X)).GenMor_mor (d.bridge (R.ofN Y)) (fun _ => R.nObj.map f)
  rw [d.mor] at h
  exact h

theorem target_cyl (y : m.targetGrid.pred X) :
    m.targetGrid.ten.cyl Y y =
      (S.genT.map (m.bundleT.mul (R.ofN X) (R.ofN Y)).hom).push
        (Sb.tensor (Y := (m.bundle (R.ofN Y)).gen) y ⊤) := by
  rw [Sb.tensor_top]
  change (aid _ ≫ₐ S.genT.map ((m.bundleT.mul (R.ofN X) (R.ofN Y)).hom ≫ₐ
    m.bundleT.map (aid _))).push _ = _
  rw [AF.map_aid, Mor.seq_aid, Mor.aid_seq]
  rfl

variable {d} {x : I → R.wires.pred X} {y : m.targetGrid.pred X}

theorem Sends.map (h : d.Sends x y) (f : Mor X Y) :
    d.Sends (fun i => R.wires.map f (x i)) (m.targetGrid.map f y) :=
  (d.genMor_N f).push h

theorem Sends.pre (h : d.Sends x y) (f : Mor Y X) :
    d.Sends (fun i => R.wires.pre f (x i)) (m.targetGrid.pre f y) :=
  (d.genMor_N f).pull h

theorem Sends.cyl (h : d.Sends x y) (Y : R.N) :
    d.Sends (fun i => R.wires.ten.cyl Y (x i)) (m.targetGrid.ten.cyl Y y) := by
  rw [target_cyl]
  simp only [wires_cyl, ← Sb.tensor_top]
  change (d.bridge ((R.ofN X).tensor (R.ofN Y))).Cut _ _
  rw [d.tensor]
  exact (h.tensor (d.bridge (R.ofN Y)).Cut_top).via _

end Diagonal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
