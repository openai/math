module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.MapAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.MapExtend
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.TwoPlaces
import OAI.NumberTheory.Langlands.SatMonoReduce
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.AFExact

/-!
## Map theory: proof
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

open Filter

private theorem cross_eq {t' : ETape P L} {f : Map t t'}
    (hp : P.Valid) (ht : t.Laws) (ht' : t'.Laws) (hf : f.Valid)
    {p j B C a b} (h : Cross p j B C a b) (w) :
    t.cross p B C w a b ≫ₐ (P.reduce p a b).map (f.S B w) =
      (P.reduce p a b).map (f.S C w) ≫ₐ t'.cross p B C w a b := by
  obtain ⟨v, hw, hb, hv⟩ := ((eventually_ge_atTop w).and
    ((eventually_gt_atTop B.mass).and (eventually_ge_atTop 0))).exists
  have eq : t.cross p B C v a b ≫ₐ (P.reduce p a b).map (f.S B v) =
      (P.reduce p a b).map (f.S C v) ≫ₐ t'.cross p B C v a b := by
    apply ((ht'.ev_sat hb).reduce_monic (P.place p) a b).cancel.mp
    rw [Mor.seq_assoc, ← AF.map_seq, ← hf.ev _ hv, AF.map_seq, ← Mor.seq_assoc,
      ht.cross_ev h hv, ← AF.map_seq, hf.ev _ hv, AF.map_seq, Mor.seq_assoc, ht'.cross_ev h hv]
  obtain ⟨i, hi⟩ := Offset.away p
  let q := Offset.prime i
  apply ((ht.sharp q C hw).away (hp.coprime trivial trivial hi) a b).cancel_left.mp
  rw [← Mor.seq_assoc, ← ht.cross_radS q h hw, Mor.seq_assoc, ← AF.map_seq, hf.radS q B hw,
    AF.map_seq, ← Mor.seq_assoc, eq, Mor.seq_assoc, ht'.cross_radS q h hw, ← Mor.seq_assoc,
    ← AF.map_seq, ← hf.radS q C hw, AF.map_seq, Mor.seq_assoc]

theorem MapTheory.proved : MapTheory where
  cross := cross_eq
  extend_valid := extendMap_valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
