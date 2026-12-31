module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Red
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RunsAt.Affine
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp

/-! Elementary consequences of the tape axioms. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid

open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable (ht : t.Valid) {p q : Nat.Primes} {u w : ℝ}
include ht

lemma exists_large (x : ℝ) : ∃ p ∈ t.uses, x < logPrime p :=
  exists_large_of_isSparse_compl ht.sparse x

lemma uses_nonempty : t.uses.Nonempty :=
  (infinite_of_isSparse_compl ht.sparse).nonempty

lemma exists_other (p : Nat.Primes) : ∃ q ∈ t.uses, q ≠ p := by
  obtain ⟨q,hq,h⟩ := ht.exists_large (logPrime p)
  exact ⟨q,hq,fun e => h.ne' (congrArg logPrime e)⟩

lemma lt_logPrime (p : Nat.Primes) : L < logPrime p :=
  ht.short.trans_lt (tapeBandwidth_lt_logPrime p)

lemma radSR_iso (hp : p ∈ t.uses) (hq : q ∈ t.uses) (hne : q ≠ p)
    (B : Box L) (h : u ≤ w) (a b : ℝ) : (t.radSR p q B u w a b).IsIso :=
  (ht.sharp B hq h).away (ht.places.coprime hq hp hne) a b

lemma radT_split (hp : p ∈ t.uses) (hu : 0 ≤ u) (h : u ≤ w) :
    ∃ i, t.radT p u w ≫ₐ i = aid _ := by
  obtain ⟨q,hq,ne⟩ := ht.exists_other p
  let f := t.radT p u w
  let g := t.radT q (w-u) w
  have iso : (bip.desc f g).IsIso :=
    ht.twoPrime hp hq ne.symm hu (sub_nonneg.mpr h) (add_sub_cancel _ _)
  refine ⟨iso.iso.inv ≫ₐ bip.fst, ?_⟩
  change f ≫ₐ _ = _
  conv_lhs => lhs; rw [← bip.inl_desc f g]
  rw [Mor.seq_assoc]
  change bip.inl ≫ₐ iso.iso.hom ≫ₐ _ = _
  rw [iso.iso.hom_inv_seq, bip.inl_fst]

lemma radTR_monic (p) (hq : q ∈ t.uses) (hu : 0 ≤ u) (h : u ≤ w) (a b) :
    (t.radTR p q u w a b).Monic := by
  obtain ⟨i,hi⟩ := ht.radT_split hq hu h
  apply Mor.Monic.of_seq (g := (P.reduce p a b).map i)
  rw [radTR, ← AF.map_seq, hi, AF.map_aid]
  exact (Mor.IsIso.aid _).monic

lemma radTG_monic (hp : p ∈ t.uses) (hu : 0 ≤ u) (h : u ≤ w) :
    (t.radTG p u w).Monic := by
  obtain ⟨i,hi⟩ := ht.radT_split hp hu h
  apply Mor.Monic.of_seq (g := (t.T w).map (t.T u) i)
  rw [radTG, Arith.Bundle.map_seq_map, hi, Arith.Bundle.map_aid]
  exact (Mor.IsIso.aid _).monic

lemma radSG_iso (hp : p ∈ t.uses) (B) (h : u ≤ w) :
    (t.radSG p B u w).IsIso :=
  (IsoA.inv_isIso _).seq ((ht.sharp B hp h).generic.seq (IsoA.hom_isIso _))

variable {B C D : Box L}

lemma res_selfG (B w) :
    t.resG B B w =
      aid _ := by
  unfold resG
  rw [ht.res_self B w, Arith.Bundle.map_aid]

lemma res_resG (w) (h : C ≤ B) (k : D ≤ C) :
    t.resG B C w ≫ₐ t.resG C D w =
      t.resG B D w := by
  unfold resG
  rw [Arith.Bundle.map_seq_map, ht.res_res w h k]

lemma ev_resG (h : C ≤ B) (k : 0 ≤ w) :
    t.evG B w ≫ₐ t.resG B C w =
      t.evG C w := by
  unfold evG resG
  rw [Arith.Bundle.map_seq_map, ht.ev_res h k]

lemma radS_resG (hp : p ∈ t.uses) (h : C ≤ B) (k : u ≤ w) :
    t.radSG p B u w ≫ₐ t.resG B C w =
      t.resG B C u ≫ₐ t.radSG p C u w := by
  unfold radSG resG
  rw [Arith.Bundle.map_seq_map, Arith.Bundle.map_seq_map, ht.radS_res hp h k]

lemma radT_evG (hp : p ∈ t.uses) (B) (h : 0 ≤ u) (k : u ≤ w) :
    t.radTG p u w ≫ₐ t.evG B w =
      t.evG B u ≫ₐ t.radSG p B u w := by
  unfold radTG evG radSG
  rw [Arith.Bundle.map_seq_map, Arith.Bundle.map_seq_map, ht.radT_ev B hp h k]

lemma res_selfR (q) (B w) (a b) :
    t.resR q B B w a b =
      aid _ := by
  unfold resR
  rw [ht.res_self B w, AF.map_aid]

lemma res_resR (q) (w) (h : C ≤ B) (k : D ≤ C) (a b) :
    t.resR q B C w a b ≫ₐ t.resR q C D w a b =
      t.resR q B D w a b := by
  unfold resR
  rw [← AF.map_seq, ht.res_res w h k]

lemma ev_resR (q) (h : C ≤ B) (k : 0 ≤ w) (a b) :
    t.evR q B w a b ≫ₐ t.resR q B C w a b =
      t.evR q C w a b := by
  unfold evR resR
  rw [← AF.map_seq, ht.ev_res h k]

lemma radS_resR (q) (hp : p ∈ t.uses) (h : C ≤ B) (k : u ≤ w) (a b) :
    t.radSR q p B u w a b ≫ₐ t.resR q B C w a b =
      t.resR q B C u a b ≫ₐ t.radSR q p C u w a b := by
  unfold radSR resR
  rw [← AF.map_seq, ← AF.map_seq, ht.radS_res hp h k]

lemma radT_evR (q) (hp : p ∈ t.uses) (B) (h : 0 ≤ u) (k : u ≤ w) (a b) :
    t.radTR q p u w a b ≫ₐ t.evR q B w a b =
      t.evR q B u a b ≫ₐ t.radSR q p B u w a b := by
  unfold radTR evR radSR
  rw [← AF.map_seq, ← AF.map_seq, ht.radT_ev B hp h k]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid

end

/-! Affinity for whole slots. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}

/-- Degree of a slot is affine in width with the expected moment as slope. -/
lemma runsAt_deg (ht : t.Valid) (B : Box L) :
    RunsAt (fun w => (t.S B w).deg) (t.mult * B.moment) := by
  obtain ⟨p,hp⟩ := ht.uses_nonempty
  obtain ⟨q,hq,h⟩ := ht.exists_other p
  have ra : RunsAt (fun w => (t.S B w).deg) ((t.S B 1).deg - (t.S B 0).deg) :=
    Arith.Place.runsAt_deg (ht.places.coprime hq hp h) (fun w => (t.S B w).obj)
      (t.radS p B) (t.radS q B) (fun _ _ => ht.sharp B hp) (fun _ _ => ht.sharp B hq)
      (fun _ _ _ h k => ht.radS_comm B hp hq (le_add_of_nonneg_right k) h (by ring))
  obtain ⟨C,hC⟩ := ht.price
  have eq := ra.rate_eq (l := t.mult * B.moment) ?_ (hC B)
  · rwa [← eq]
  · intro w
    ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid

end
