module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.CutFam.Invariant
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Split
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.RefineEstimate

/-!
## Darboux characterization of the slope
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

namespace CutFam

variable {B : Box L}

abbrev portion (c : t.CutFam B) (I : FBand L) :=
  c.restrict (B.withBand I)

/-- An invariant rational cut splitting generically under subdivision.
It suffices to test the splitting at width zero. -/
structure Distributed (c : t.CutFam B) : Prop where
  invariant : c.Invariant
  rational : c.Rational
  split {s : Finset (FBand L)} : FBand.Partition s B.band.lo B.band.hi →
    c 0 = s.sup fun I => (t.resG B (B.withBand I) 0).push (c.portion I 0)

/-- Rank of the subband part. -/
def weight (c : t.CutFam B) (I : FBand L) : ℝ :=
  R.rank (c.portion I 0).obj

variable (ht : t.Valid) {c d : t.CutFam B}

theorem weight_le (h : c 0 ≤ d 0) (I : FBand L) : c.weight I ≤ d.weight I :=
  rk_mono ((t.resG ..).pull_mono h)

include ht

theorem Distributed.total (hc : c.Distributed) {s} (hs : FBand.Partition s B.band.lo B.band.hi) :
    R.rank (c 0).obj = ∑ I ∈ s, c.weight I := by
  rw [hc.split hs]
  exact ht.subdiv_rank hs _

theorem Distributed.sum_rates (hc : c.Distributed) {s} (hs : FBand.Partition s B.band.lo B.band.hi) :
    c.rate = ∑ I ∈ s, (c.portion I).rate :=
  ht.rate_split hs c hc.invariant _
    (fun _ hi => hc.invariant.restrict ht.toLaws (subdiv_le hs hi))
    (fun _ _ => hc.rational.restrict _) (hc.split hs)

/-- Integral of frequency against subband ranks, by lower and upper sums. -/
def CostIntegral (c d : t.CutFam B) (x : ℝ) : Prop :=
  ∀ s : Finset (FBand L), FBand.Partition s B.band.lo B.band.hi →
    ∑ I ∈ s, (d.weight I - c.weight I) * I.lower ≤ x ∧
    x ≤ ∑ I ∈ s, (d.weight I - c.weight I) * I.upper

theorem CostIntegral.le {x y : ℝ} (hx : c.CostIntegral d x) (hy : c.CostIntegral d y) : x ≤ y := by
  refine sub_nonpos.mp (B.band.nonpos_of_refine (t.mult * B.age) fun s hs =>
    le_trans (sub_le_sub (hx s hs).2 (hy s hs).1) ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [← mul_sub, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((sub_le_self _ (R.rank_nonneg _)).trans ?_) I.moment_pos.le
  rw [mul_assoc]
  exact (rk_mono (show d.portion I 0 ≤ ⊤ from le_top)).trans_eq
    ((Sb.rk_top _).trans (ht.rankS _ _))

/-- The slope difference is the unique number characterized by Darboux bounds. -/
theorem costIntegral (g : t.DepthLaws) (hc : c.Distributed) (hd : d.Distributed)
    (h : c 0 ≤ d 0) (x : ℝ) :
    c.CostIntegral d x ↔ x = d.rate - c.rate := by
  suffices k : c.CostIntegral d (d.rate - c.rate) from
    ⟨fun l => le_antisymm (l.le ht k) (k.le ht l), fun e => e.symm ▸ k⟩
  intro s hs
  rw [hc.sum_rates ht hs, hd.sum_rates ht hs, ← Finset.sum_sub_distrib]
  have k (I) (hi : I ∈ s) :=
    g.bounds (hc.invariant.restrict ht.toLaws (subdiv_le hs hi)) (hc.rational.restrict _)
      (hd.invariant.restrict ht.toLaws (subdiv_le hs hi)) (hd.rational.restrict _)
      ((t.resG ..).pull_mono h)
  exact ⟨Finset.sum_le_sum (fun I hi => (k I hi).1), Finset.sum_le_sum (fun I hi => (k I hi).2)⟩

end CutFam

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
