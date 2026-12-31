module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RunsAt.Affine
import OAI.NumberTheory.Langlands.SatMonoReduce
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Elementary consequences of the emitter tape axioms

Analogous to the primal side (`Tape.Valid.Basics`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith.Bundle

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

section

variable (t : ETape P L) (p : Nat.Primes)

abbrev evR (B : Box L) (w a b) := (P.reduce p a b).map (t.ev B w)
abbrev resR (B C : Box L) (w a b) := (P.reduce p a b).map (t.res B C w)
abbrev radTR (q : Nat.Primes) (u w a b) := (P.reduce p a b).map (t.radT q u w)
abbrev radSR (q : Nat.Primes) (B : Box L) (u w a b) := (P.reduce p a b).map (t.radS q B u w)

end

variable {t : ETape P L} {p q : Nat.Primes} {u w : ℝ} {B C D : Box L}

namespace Laws

variable (ht : t.Laws)
include ht

lemma lt_logPrime (p) : L < logPrime p :=
  ht.short.trans_lt (tapeBandwidth_lt_logPrime p)

lemma period_mass_lt (p) (B : Box L) : B.mass < B.age * logPrime p :=
  mul_lt_mul_of_pos_left (B.band.len_le.trans_lt (ht.lt_logPrime p)) B.pos

lemma radT_split (p) (hu : 0 ≤ u) (h : u ≤ w) :
    ∃ i, i ≫ₐ t.radT p u w = aid _ := by
  obtain ⟨q,ne⟩ := exists_ne p
  let f := t.radT p u w
  let g := t.radT q (w-u) w
  have iso : (bip.lift f g).IsIso :=
    ht.twoPrime ne.symm hu (sub_nonneg.mpr h) (add_sub_cancel _ _)
  obtain ⟨i,_,hi⟩ := iso
  refine ⟨bip.inl ≫ₐ i, ?_⟩
  change _ ≫ₐ f = _
  rw [← bip.lift_fst f g, Mor.seq_assoc, ← Mor.seq_assoc i, hi,
    Mor.aid_seq, bip.inl_fst]

lemma radTR_epic (p q) (hu : 0 ≤ u) (h : u ≤ w) (a b) :
    (t.radTR p q u w a b).Epic := by
  obtain ⟨i,hi⟩ := ht.radT_split q hu h
  apply Mor.Epic.of_seq (f := (P.reduce p a b).map i)
  rw [radTR, ← AF.map_seq, hi, AF.map_aid]
  exact (Mor.IsIso.aid _).epic

lemma radTG_epic (p) (hu : 0 ≤ u) (h : u ≤ w) : (t.radTG p u w).Epic := by
  obtain ⟨i,hi⟩ := ht.radT_split p hu h
  apply Mor.Epic.of_seq (f := (t.T u).map (t.T w) i)
  rw [radTG, map_seq_map, hi, map_aid]
  exact (Mor.IsIso.aid _).epic

lemma radSG_iso (p B) (h : u ≤ w) : (t.radSG p B u w).IsIso :=
  (IsoA.inv_isIso _).seq ((ht.sharp p B h).generic.seq (IsoA.hom_isIso _))

lemma evG_monic (h : B.mass < w) : (t.evG B w).Monic :=
  ((t.S B w).monic_map_iff _ _).mpr (ht.ev_sat h).monic

lemma resG_monic (h : C ≤ B) (w) : (t.resG B C w).Monic :=
  ((t.S C w).monic_map_iff _ _).mpr (ht.res_sat w h).monic

lemma evR_monic (p) (h : B.mass < w) (a b) : (t.evR p B w a b).Monic :=
  (ht.ev_sat h).reduce_monic _ _ _

lemma resR_monic (p) (h : C ≤ B) (w a b) : (t.resR p B C w a b).Monic :=
  (ht.res_sat w h).reduce_monic _ _ _

lemma res_selfG (B w) : t.resG B B w = aid _ := by rw [resG, ht.res_self, map_aid]

lemma res_resG (w) (h : C ≤ B) (k : D ≤ C) :
    t.resG C D w ≫ₐ t.resG B C w = t.resG B D w := by
  rw [resG, resG, map_seq_map, ht.res_res w h k]

lemma res_evG (h : C ≤ B) (k : 0 ≤ w) :
    t.resG B C w ≫ₐ t.evG B w = t.evG C w := by
  rw [resG, evG, map_seq_map, ht.res_ev h k]

lemma res_radSG (p) (h : C ≤ B) (k : u ≤ w) :
    t.resG B C w ≫ₐ t.radSG p B u w = t.radSG p C u w ≫ₐ t.resG B C u := by
  unfold resG radSG
  rw [map_seq_map, map_seq_map, ht.res_radS p h k]

lemma ev_radTG (p B) (h : 0 ≤ u) (k : u ≤ w) :
    t.evG B w ≫ₐ t.radTG p u w = t.radSG p B u w ≫ₐ t.evG B u := by
  unfold evG radTG radSG
  rw [map_seq_map, map_seq_map, ht.ev_radT p B h k]

lemma res_selfR (p B w a b) : t.resR p B B w a b = aid _ := by
  rw [resR, ht.res_self, AF.map_aid]

lemma res_resR (p w) (h : C ≤ B) (k : D ≤ C) (a b) :
    t.resR p C D w a b ≫ₐ t.resR p B C w a b = t.resR p B D w a b := by
  unfold resR
  rw [← AF.map_seq, ht.res_res w h k]

lemma res_evR (p) (h : C ≤ B) (k : 0 ≤ w) (a b) :
    t.resR p B C w a b ≫ₐ t.evR p B w a b = t.evR p C w a b := by
  unfold resR evR
  rw [← AF.map_seq, ht.res_ev h k]

lemma res_radSR (p q) (h : C ≤ B) (k : u ≤ w) (a b) :
    t.resR p B C w a b ≫ₐ t.radSR p q B u w a b =
      t.radSR p q C u w a b ≫ₐ t.resR p B C u a b := by
  unfold resR radSR
  rw [← AF.map_seq, ← AF.map_seq, ht.res_radS q h k]

lemma ev_radTR (p q B) (h : 0 ≤ u) (k : u ≤ w) (a b) :
    t.evR p B w a b ≫ₐ t.radTR p q u w a b =
      t.radSR p q B u w a b ≫ₐ t.evR p B u a b := by
  unfold evR radTR radSR
  rw [← AF.map_seq, ← AF.map_seq, ht.ev_radT q B h k]

end Laws

namespace Valid

variable (ht : t.Valid)
include ht

lemma coprime (h : p ≠ q) : (P.place p).Coprime (P.place q) :=
  ht.places.coprime (Set.mem_univ _) (Set.mem_univ _) h

lemma radSR_iso (hne : q ≠ p) (B : Box L) (h : u ≤ w) (a b) :
    (t.radSR p q B u w a b).IsIso :=
  (ht.sharp q B h).away (ht.coprime hne) a b

lemma runsAt_deg (B : Box L) :
    RunsAt (fun w ↦ (t.S B w).deg) (-(t.mult * B.moment)) := by
  let p : Nat.Primes := default
  obtain ⟨q,ne⟩ := exists_ne p
  have ra : RunsAt (fun w ↦ -(t.S B w).deg) (-(t.S B 1).deg - -(t.S B 0).deg) :=
    Arith.Place.runsAt_deg_rev (ht.coprime ne) (fun w ↦ (t.S B w).obj)
      (t.radS p B) (t.radS q B) (fun _ _ => ht.sharp p B) (fun _ _ => ht.sharp q B)
      (fun _ _ _ h k => ht.radS_comm q p B h (le_add_of_nonneg_right k) (by ring))
  obtain ⟨M,hM⟩ := ht.price
  have eq := ra.rate_eq (l := t.mult * B.moment) (by intro w; ring) (hM B)
  rw [← eq]
  intro w
  linarith only [ra w]

end Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
