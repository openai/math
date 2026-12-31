module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Iso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleTI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Iso.IsoOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Square.SquareBundle
import OAI.NumberTheory.Langlands.AF
import OAI.NumberTheory.Langlands.FunctorStrict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.SbFactor

/-! # Linking tensor bus paths -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cadence

open ArithmeticIntersections Arith
open scoped Ac

variable {R S T : Arith} {X Y Z : R.B}

lemma trace_seq (f : Mor X Y) (g : Mor Y Z) :
    traceWire (f ≫ₐ g) = traceWire f ≫ᵣ traceWire g := by
  simp only [traceWire, R.gen.map_seq, RelA.seq_asRel]

lemma trace_inj : Function.Injective (traceWire (A := X) (B := Y)) := by
  intro f g h
  suffices R.gen.map f = R.gen.map g from Bundle.map_injective X Y this
  exact Mor.graph_injective (congrArg RelA.sb h)

namespace Bus

private lemma eq {m n : Bus R S} (e : m.F = n.F) (h : HEq m.step n.step) : m = n := by
  cases m
  cases n
  cases e
  cases h
  rfl

lemma id_seq (m : Bus R S) : (id R).seq m = m :=
  eq (TFun.id_seq m.F) .rfl

lemma seq_id (m : Bus R S) : m.seq (id S) = m :=
  eq (TFun.seq_id m.F) .rfl

variable {m n p : Bus R S}

def Link.trans (x : Link m n) (y : Link n p) : Link m p where
  iso := x.iso.trans y.iso
  across A B r := by
    change _ ≫ᵣ traceWire ((x.iso.app B).hom ≫ₐ (y.iso.app B).hom) =
      traceWire ((x.iso.app A).hom ≫ₐ (y.iso.app A).hom) ≫ᵣ _
    rw [trace_seq, trace_seq, ← RelA.seq_assoc, x.across, RelA.seq_assoc,
      y.across, RelA.seq_assoc]

def Link.refl (m : Bus R S) : Link m m where
  iso := .refl _
  across A B r := by
    change _ ≫ᵣ traceWire (aid _) = traceWire (aid _) ≫ᵣ _
    simp [traceWire]

end Bus

def bus (m : TMap R S) : Bus R S where
  F := m.bundleT
  step _ _ := m.g.relMap
  graph {A B} f := by
    change m.g.relMap ((A : R.Bundle).map B (R.obj.map f)).asRel =
      ((m.bundle A).map (m.bundle B) (m.c.map (R.obj.map f))).asRel
    erw [m.bundle_map, AF.relMap_asRel]

def link {m n : TMap R S} (e : m.Iso n) : (bus m).Link (bus n) where
  iso := m.bundleTI e.c
  across A B r := by
    let g : AI m.g n.g := e.g.toAI
    change m.g.relMap r ≫ᵣ
        ((m.bundle B).map (n.bundle B) (e.c.app (R.obj B)).hom).asRel =
      ((m.bundle A).map (n.bundle A) (e.c.app (R.obj A)).hom).asRel ≫ᵣ n.g.relMap r
    erw [e.square.bundle_map B, e.square.bundle_map A]
    exact g.relMap_natural r

def linkId (R : Arith) : (bus (Map.id R).toTMap).Link (.id _) where
  iso := Map.idBundleTI R
  across A B r := by
    let f := Map.id R
    have e (X : R.Bundle) : (f.bundle X).map X (aid _) = aid _ := by
      rw [Bundle.map]
      erw [Map.id_bundle_iso X, R.η.map_aid]
      simp
    change (AF.id _).relMap r ≫ᵣ ((f.bundle B).map B (aid _)).asRel =
      ((f.bundle A).map A (aid _)).asRel ≫ᵣ r
    erw [e,e]
    simp
    exact RelA.seq_refl _

def linkSeq (m : TMap R S) (n : TMap S T) :
    ((bus m).seq (bus n)).Link (bus (m.seq n)) where
  iso := (m.seqBundleTI n).symm
  across A B r := by
    have e (X : R.Bundle) :
        (n.bundle (m.bundle X)).map ((m.seq n).bundle X) (aid _) = aid _ := by
      rw [Bundle.map]
      erw [m.seq_bundle_iso n.toAddMap X, T.η.map_aid]
      simp
    change n.g.relMap (m.g.relMap r) ≫ᵣ
        ((n.bundle (m.bundle B)).map ((m.seq n).bundle B) (aid _)).asRel =
      ((n.bundle (m.bundle A)).map ((m.seq n).bundle A) (aid _)).asRel ≫ᵣ (m.g.seq n.g).relMap r
    erw [e,e,m.exactG.seq_relMap]
    simp
    exact RelA.seq_refl _

end OAI.NumberTheory.Langlands.FundamentalCurve.Cadence
