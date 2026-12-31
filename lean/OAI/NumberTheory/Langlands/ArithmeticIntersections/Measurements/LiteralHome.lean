module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Realization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WatchLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Stock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ShelfGate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Panel.PanelTiles
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LiteralLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm

/-! The literal identity for array wires. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Arith Elim
open scoped Ac

variable {I : Type} {c : Clock I} {R : I → Arith}

namespace Kite

variable (p : Kite c) (J : ∀ i, Ribbon (R i).B) (i : I)

private def board :
    Panel (stock J p.C i).gen (stock J p.X i).gen (stock J p.Y i).gen
      (stock J (p.X.tensor p.Y) i).gen (stock J p.wire i).gen where
  pair := stockZip J _ _ i
  roof := stockZip J _ _ i
  gate := (R i).gen.iso (shelfPerm (J i) i p.wire ((p.g.both p.h).perm i))

private def turn (Y : PureWire c) (g : Control p.C Y) (j : p.C.idx i) :
    IsoA (stock J Y i).gen (stock J Y i).gen :=
  (R i).gen.iso (shelfPerm (J i) i Y (g.run i j))

private theorem board_splits [Coherent (R i)] (H : (R i).Bundle) :
    (p.board J i).Splits (R i).wireSys H.gen := by
  let := Fintype.ofFinite (p.C.idx i)
  let d := (R i).gen.mapBipro (shelf (J i) p.C i)
  refine Panel.tiles _ (p.board J i) d.incl d.proj d.total
    (p.turn J i _ p.g) (p.turn J i _ p.h) (p.turn J i _ (p.g.both p.h))
    (fun j => ?_) (fun j => ?_) (fun j => ?_) _
  · have e := congrArg (R i).gen.map (shelfMul_prod (J i) i p.X p.Y (p.g.run i j) (p.h.run i j))
    simp only [AF.map_seq, gen_map_tMap] at e
    exact e
  · have e := congrArg (R i).gen.map (shelfMul_enter (J i) i p.C _ (p.g.both p.h) j)
    simp only [AF.map_seq, gen_map_tMap, AF.map_aid] at e
    exact e
  · have e := congrArg (R i).gen.map (shelfMul_leave (J i) i p.C _ (p.g.both p.h) j)
    simp only [AF.map_seq, gen_map_tMap, AF.map_aid] at e
    exact e

end Kite

variable [∀ i, Coherent (R i)]
  {J : ∀ i, Ribbon (R i).B}
  {O L : Arith} [Full O] [Trimmed O] {s : Map O L} {l : ALim c.U R s}
  {F : Frame c O.B} (h : F.Ground) (r : F.Realization J l.pass)
include r

public theorem Literal.home : Literal h (Hub.home O) := by
  intro p H
  let b := r.stockBridge
  have mul (X Y) : ((b X).tensor (b Y)).GenMor (b (X.tensor Y))
      (fun i => (stockZip J X Y i).hom) ((F.field (Hub.home O)).mul X Y).hom := by
    erw [F.field_mul, Hub.home_map, Hub.home_mul, Mor.aid_seq]
    exact r.stock_zip X Y
  have gate : (b p.wire).GenMor (b p.wire) (fun i => (p.board J i).gate.hom)
      ((Hub.home O).F.map (p.gate.iso h.toLaw).hom) := by
    erw [Hub.home_map]
    exact r.stock_map p.wire p.wire (fun i => moveMatrix (p.gate.run i))
  exact Panel.splits_limit (l := l) (b p.C) (b p.X) (b p.Y) (b (p.X.tensor p.Y)) (b p.wire)
    (p.board J) (p.panel h (Hub.home O)) (mul p.X p.Y) (mul p.C _) gate
    (fun i => p.board_splits J i) H

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
