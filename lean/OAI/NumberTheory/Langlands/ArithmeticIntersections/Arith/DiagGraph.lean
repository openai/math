module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.ResolutionArrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Loc
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Graphs at diagonal wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

/-- As in `LWireBasic`. -/
theorem view_graph (R : Arith) [R.NeutralTensor] {X Y} (f : R.view.A X Y) :
    (R.view.graph f : (R.ofN (bip X Y)).Cut) = (R.ng.map f).graph := by
  change R.nIncl.genGraph (R.ng.map f) = _
  ext v
  erw [AF.genGraph, AF.mem_graphSb, Mor.mem_graph]
  let a := (R.ofN X).bip (R.ofN Y)
  change (R.ng.map f).act ((a.map _ bip.fst).act v) =
    (a.map _ bip.snd).act v ↔ _
  rw [Bundle.map_fst, Bundle.map_snd]

namespace Diagonal

variable {C : Ac} {I : Type} {U : UFrame I} {R S : Arith}
  {p : Passage U (fun _ => R) S} {m : Map R S}
  (d : Diagonal p m) (F : AF C R.B) {X Y : C}

private lemma bipIso_graph (f : Mor (F.bundle X).gen (F.bundle Y).gen) :
    ((F.seq R.gen).bipIso X Y).hom.push (F.genGraph f) = f.graph := by
  let e := (F.seq R.gen).bipIso X Y
  have he : F.genGraph f = e.hom.pull f.graph := by
    ext v
    rw [AF.genGraph, AF.mem_graphSb, Mor.mem_pull, Mor.mem_graph]
    simp only [← Mor.seq_apply, e, AF.bipIso_hom_fst, AF.bipIso_hom_snd]
  rw [he]; exact e.hom_isIso.epic.push_pull _

theorem graph_wire {f : I → Mor (F.bundle X).gen (F.bundle Y).gen} {g}
    (h : (d.bridge (F.bundle (bip X Y))).Cut (fun i => F.genGraph (f i))
      ((F.seq m.bundleAF).genGraph g)) :
    (d.bridge (F.bundle X)).GenMor (d.bridge (F.bundle Y)) f g := by
  let G := F.seq m.bundleAF
  have hm {X Y} (k : Mor X Y) :
      (d.bridge (F.bundle X)).GenMor (d.bridge (F.bundle Y))
        (fun _ => (F.seq R.gen).map k) ((G.seq S.gen).map k) := by
    have e := (d.bridge (F.bundle X)).GenMor_mor (d.bridge (F.bundle Y))
      (fun _ => R.obj.map (F.map k))
    rw [d.mor] at e
    exact e
  have hb : (d.bridge (F.bundle (bip X Y))).GenMor
      ((d.bridge (F.bundle X)).bip (d.bridge (F.bundle Y)))
      (fun _ => ((F.seq R.gen).bipIso X Y).hom)
      (((F.seq m.bundleAF).seq S.gen).bipIso X Y).hom :=
    (hm bip.fst).lift (hm bip.snd)
  have t := hb.push h
  simp_rw [bipIso_graph] at t
  exact t

end Diagonal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
