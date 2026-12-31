module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
import OAI.NumberTheory.Langlands.Finset.Direct
public import Mathlib.Order.SupIndep

/-!
## Periods and subdivision in emitter tapes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

lemma push_finSup {C : Ac} [Abel C] {X Y : C} (f : Mor X Y)
    {ι : Type*} (s : Finset ι) (g : ι → Sb X) :
    f.push (s.sup g) = s.sup (fun i ↦ f.push (g i)) := by
  refine le_antisymm (Mor.push_le_iff.mpr (Finset.sup_le ?_)) ?_
  · exact fun i hi => Mor.push_le_iff.mp (Finset.le_sup (f := fun i ↦ f.push (g i)) hi)
  · exact Finset.sup_le fun i hi => f.push_mono (Finset.le_sup hi)

variable {s : Finset (FBand L)} {B : Box L}

lemma subdiv_le {I} (hs : FBand.Partition s B.band.lo B.band.hi) (h : I ∈ s) :
    B.withBand I ≤ B :=
  ⟨hs.bound h, le_rfl⟩

lemma subdiv_mass (hs : FBand.Partition s B.band.lo B.band.hi) :
    ∑ I ∈ s, (B.withBand I).mass = B.mass := by
  change ∑ I ∈ s, B.age * I.len = _
  rw [← Finset.mul_sum, hs.sum_len]
  rfl

lemma subdiv_moment (hs : FBand.Partition s B.band.lo B.band.hi) :
    ∑ I ∈ s, (B.withBand I).moment = B.moment := by
  change ∑ I ∈ s, B.age * I.moment = _
  rw [← Finset.mul_sum, hs.sum_moment]
  rfl

namespace Valid

open Langlands

variable {p : Nat.Primes} {a b w : ℝ}

private lemma rk_push {X Y : R.C} [IsTorsion X] [IsTorsion Y]
    {f : Mor X Y} (hf : f.Monic) (S : Sb X) :
    rk (f.push S) = rk S :=
  R.deg_push_of_monic hf S

variable (ht : t.Valid)
include ht

private lemma rk_reduction (A : R.Bundle) :
    rk (⊤ : Sb (P.reduce p a b A.obj)) = width a b * A.rank := by
  rw [ht.places.rk_top (Set.mem_univ p) a b A, Sb.rk_top]; rfl

private lemma rk_period (a b) (hw : w = B.age * logPrime p) :
    rk (t.evR p B w a b).range = width a b * (t.mult * B.mass) := by
  have lt : B.mass < w := hw ▸ ht.period_mass_lt p B
  rw [← Mor.push_top, rk_push (ht.evR_monic p lt a b), ht.rk_reduction (t.S B w), ht.rankS]

lemma period_indep {x y h} (hh : 0 < h) (hab : a ≤ b)
    (hs : FBand.Partition s x y) (hp : y - x = logPrime p) (hw : w = h * logPrime p) :
    s.SupIndep (fun I ↦ (t.evR p ⟨I,h,hh⟩ w a b).range) := by
  refine Finset.supIndep_of_sum_le_rk_sup rk_sb_bot (le_of_eq ?_)
  have hw0 : 0 ≤ w := hw ▸ mul_nonneg hh.le (hp ▸ sub_nonneg.mpr hs.le)
  have e : s.sup (fun I ↦ (t.evR p ⟨I,h,hh⟩ w a b).range) = ⊤ := ht.period hh hs hp hw hab
  rw [e, ht.rk_reduction (t.T w), ht.rank hw0]
  simp_rw [ht.rk_period (B := ⟨_, h, hh⟩) a b hw, Box.mass, ← Finset.mul_sum]
  rw [hs.sum_len, hp, ← hw]

section

variable (hs : FBand.Partition s B.band.lo B.band.hi)
include hs

private lemma subdiv_period (hab : a ≤ b) (hw : w = B.age * logPrime p) :
    s.sup (fun I ↦ (t.resR p B (B.withBand I) w a b).range) = ⊤ := by
  classical
  have len : B.band.hi - B.band.lo < logPrime p :=
    B.band.len_le.trans_lt (ht.lt_logPrime p)
  obtain ⟨r,hr⟩ := FBand.exists_partition (sub_le_iff_le_add.mp len.le) ht.pos
  have ind : s.SupIndep (fun I ↦ (t.evR p (B.withBand I) w a b).range) :=
    (ht.period_indep B.pos hab (hs.union hr) (add_sub_cancel_right ..) hw).subset
      Finset.subset_union_left
  have lt : B.mass < w := hw ▸ ht.period_mass_lt p B
  have hw0 : 0 ≤ w := B.mass_pos.le.trans lt.le
  have e :
      (t.evR p B w a b).push (s.sup (fun I ↦ (t.resR p B (B.withBand I) w a b).range)) =
      s.sup (fun I ↦ (t.evR p (B.withBand I) w a b).range) := by
    rw [push_finSup]
    refine Finset.sup_congr rfl fun I hi => ?_
    rw [← Mor.range_seq, ht.res_evR p (subdiv_le hs hi) hw0]
  refine eq_of_le_of_rk_ge le_top (le_of_eq ?_)
  rw [ht.rk_reduction (t.S B w), ht.rankS, ← rk_push (ht.evR_monic p lt a b), e,
    ind.rk_sup rk_sb_bot]
  rw [← subdiv_mass hs, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ => (ht.rk_period (B := B.withBand I) a b hw).symm

private lemma subdiv_span_iff (p a b) {u} (h : u ≤ w) :
    s.sup (fun I ↦ (t.resR p B (B.withBand I) w a b).range) = ⊤ ↔
      s.sup (fun I ↦ (t.resR p B (B.withBand I) u a b).range) = ⊤ := by
  obtain ⟨q,ne⟩ := exists_ne p
  have iso := ht.radSR_iso ne B h a b
  rw [← iso.monic.push_injective.eq_iff, push_finSup, Mor.push_top, iso.epic.range]
  convert Iff.rfl using 2
  refine Finset.sup_congr rfl fun I hi => ?_
  rw [← Mor.range_seq, ht.res_radSR p q (subdiv_le hs hi) h, Mor.range_seq,
    (ht.radSR_iso ne _ h a b).epic.range, Mor.push_top]

end

lemma resR_subdivide (w) (hs : FBand.Partition s B.band.lo B.band.hi)
    (p) (hab : a ≤ b) :
    s.sup (fun I ↦ (t.resR p B (B.withBand I) w a b).range) = ⊤ ∧
    s.SupIndep (fun I ↦ (t.resR p B (B.withBand I) w a b).range) := by
  have span : s.sup (fun I ↦ (t.resR p B (B.withBand I) w a b).range) = ⊤ := by
    have e := ht.subdiv_period (p := p) hs hab rfl
    rcases le_total w (B.age * logPrime p) with h|h
    · exact (ht.subdiv_span_iff hs p a b h).mp e
    exact (ht.subdiv_span_iff hs p a b h).mpr e
  refine ⟨span, Finset.supIndep_of_sum_le_rk_sup rk_sb_bot (le_of_eq ?_)⟩
  rw [span, ht.rk_reduction (t.S B w), ht.rankS, ← subdiv_mass hs, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hi => ?_
  rw [← Mor.push_top, rk_push (ht.resR_monic p (subdiv_le hs hi) w a b),
    ht.rk_reduction (t.S _ w), ht.rankS]

lemma resG_subdivide (w) (hs : FBand.Partition s B.band.lo B.band.hi) :
    s.sup (fun I ↦ (t.resG B (B.withBand I) w).range) = ⊤ ∧
    s.SupIndep (fun I ↦ (t.resG B (B.withBand I) w).range) := by
  let p : Nat.Primes := default
  have hp := Set.mem_univ p
  have span : s.sup (fun I ↦ (t.resG B (B.withBand I) w).range) = ⊤ := by
    let X := s.sup (fun I ↦ (t.resG B (B.withBand I) w).range)
    have e : P.sp p 0 1 (t.S B w) X = ⊤ := by
      apply top_unique
      rw [← (ht.resR_subdivide w hs p zero_le_one).1]
      refine Finset.sup_le fun I hi => ?_
      rw [← Mor.push_top, ← ht.places.sp_top hp 0 1 (t.S (B.withBand I) w)]
      refine ht.places.push_sp_le hp _ _ _ ?_
      rw [Mor.push_top]
      exact Finset.le_sup (f := fun I ↦ (t.resG B (B.withBand I) w).range) hi
    have k := congrArg Ranked.rk e
    rw [ht.places.rk_sp hp, ht.places.rk_top hp 0 1 (t.S B w), width, sub_zero,
      max_eq_left zero_le_one, one_mul, one_mul] at k
    exact eq_of_le_of_rk_ge le_top k.ge
  refine ⟨span, Finset.supIndep_of_sum_le_rk_sup (Sb.rk_bot _) (le_of_eq ?_)⟩
  rw [span, Sb.rk_top]
  change _ = (t.S B w).rank
  rw [ht.rankS, ← subdiv_mass hs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I hi =>
    ((len R.G).rk_monic (ht.resG_monic (subdiv_le hs hi) w)).trans (ht.rankS _ w)

end Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
