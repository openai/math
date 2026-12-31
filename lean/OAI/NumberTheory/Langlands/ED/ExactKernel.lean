module

public import OAI.NumberTheory.Langlands.ED.Mix.HeightMixLands
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.AF

/-! # API: exact two-pencil kernel degree -/

public section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections Arith

variable [Division]

class Mix.ExactKernelAPI : Prop where
  formula {R : Arith} {s : Scalar R} (hs : s.Valid)
      {A B : Diagram Unit R.B} (ha : s.Horizontal A) (hb : s.Horizontal B)
      {neg} (t : Test neg) :
    t.rank A.graph B.graph = brank (A 0) * brank (B 0) ∧
    t.degree A.graph B.graph = (bill s neg A B : EReal)

variable {d : Type} [Fintype d] {R S T : Arith}

theorem Diagram.graph_post_map (A : Diagram d R.B) (m : AddMap R S) :
    A.graph.post m = (A.post m.bundleAF).graph := by
  unfold graph RelDiagram.post
  congr 1
  funext W V f
  rw [AF.relMap_asRel]
  exact congrArg Mor.asRel (m.bundle_map (A W) (A V) (R.obj.map (A.map f))).symm

theorem Diagram.post_map_seq (A : Diagram d R.B) (m : AddMap R S) (n : AddMap S T) :
    A.post (m.seq n).bundleAF = (A.post m.bundleAF).post n.bundleAF :=
  congrArg (fun (i : ∀ _W, IsoA _ _) => (⟨fun W =>
      { n.bundle (m.bundle (A W)) with iso := i W },
      ((A.post m.bundleAF).post n.bundleAF).map⟩ : Diagram d T.B))
    (funext fun W => m.seq_bundle_iso n (A W))

end OAI.NumberTheory.Langlands.ED
