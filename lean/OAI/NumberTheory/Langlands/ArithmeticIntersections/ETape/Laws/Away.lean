module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.SatMonoReduce

/-!
## A box at broad width survives across an away-radix
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

theorem Laws.away (ht : t.Laws) {q : Nat.Primes} {B : Box L} {u w : ℝ}
    (hu : B.mass < u) (h : u ≤ w)
    {v : R.Place} (s : Specialization v) [s.Good]
    (cp : (P.place q).Coprime v) (a b : ℝ) :
    s.sp a b (t.T w) (t.evG B w).range ⊓ ((v.reduce a b).map (t.radT q u w)).ker = ⊥ := by
  rw [evG, s.sp_range_sat _ _ _ _ (ht.ev_sat (hu.trans_le h)), inf_comm,
    ← Mor.push_pull, ← Mor.ker_seq, ← AF.map_seq,
    ht.ev_radT q B (B.mass_pos.le.trans hu.le) h, AF.map_seq]
  have mon := ((ht.sharp q B h).away cp a b).monic.seq ((ht.ev_sat hu).reduce_monic v a b)
  rw [mon.ker, Mor.push_bot]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
