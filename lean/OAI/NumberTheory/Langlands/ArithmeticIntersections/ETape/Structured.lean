module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Split
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.RefineEstimate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
## The uniform rate formula and discharge of structure laws
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

lemma slope_cmp {a b : ℝ} (k : ℝ) (h : ∀ x : ℝ, 0 ≤ x → x * a ≤ x * b + k) : a ≤ b := by
  by_contra! lt
  obtain ⟨x,hx⟩ := exists_gt (max 0 (k / (a-b)))
  obtain ⟨pos,gt⟩ := max_lt_iff.mp hx
  rw [div_lt_iff₀ (sub_pos.mpr lt)] at gt
  linarith only [gt, h x pos.le]

namespace Valid

variable (ht : t.Valid) {B : Box L} {c : t.CutFam B}
include ht

lemma lower_slope (B : Box L) (p) {a r : ℝ}
    (h : ∀ u : ℝ, u ≤ 0 → 0 ≤ B.lowerDepth p (0-u) →
      (P.place p).weight * B.lowerDepth p (0-u) * r ≤ (0-u) * a) :
    r * B.band.lower ≤ a := by
  refine slope_cmp (B.age * logPrime p * a) fun x hx => ?_
  let s := x + B.age * logPrime p
  have hs : 0 ≤ s := add_nonneg hx (mul_nonneg B.pos.le (logPrime_pos p).le)
  have k := h (-s) (neg_nonpos.mpr hs) (mul_nonneg (le_max_right ..) B.band.lower_pos.le)
  rw [ht.places.weight (Set.mem_univ p), Box.lowerDepth, zero_sub, neg_neg,
    add_sub_cancel_right, max_eq_left hx] at k
  unfold s at k
  linarith only [k]

lemma rate_lower (hc : c.Invariant) (rc : c.Rational) :
    R.rank (c 0).obj * B.band.lower ≤ c.rate := by
  let p : Nat.Primes := default
  refine ht.lower_slope B p fun u hu hd => ?_
  refine le_trans ((ht.lower p B hu).sub_lower (rc 0) (rc u) (ht.sharp p B hu).generic
    (hc.pull ht.toLaws p hu) hd) ?_
  change c.deg u - c.deg 0 ≤ _
  rw [(ht.runs hc rc).diff]
  exact le_of_eq (by ring)

lemma quotient_rate_lower (hc : c.Invariant) (rc : c.Rational) :
    (t.mult * B.mass - R.rank (c 0).obj) * B.band.lower ≤ t.mult * B.moment - c.rate := by
  rw [← ht.rankS B 0]
  let p : Nat.Primes := default
  refine ht.lower_slope B p fun u hu hd => ?_
  refine le_trans ((ht.lower p B hu).quot_lower (rc 0) (rc u) (ht.sharp p B hu).generic
    (hc.pull ht.toLaws p hu) hd) ?_
  refine le_of_eq (((ht.runsAt_deg B).sub (ht.runs hc rc)).diff u 0 |>.trans ?_)
  ring

lemma rate_error (hc : c.Invariant) (rc : c.Rational) {r}
    (hr : R.rank (c 0).obj = r * B.mass) :
    |c.rate - r * B.moment| ≤ t.mult * B.age * (B.band.len * B.band.moment) := by
  have h0 : 0 ≤ r :=
    (mul_nonneg_iff_of_pos_right B.mass_pos).mp (hr ▸ R.rank_nonneg _)
  have h1 : r ≤ t.mult := by
    apply le_of_mul_le_mul_right _ B.mass_pos
    rw [← hr, ← ht.rankS B 0]
    exact (rk_mono (show c 0 ≤ ⊤ from le_top)).trans_eq (Sb.rk_top _)
  have b : 0 ≤ B.moment - B.mass * B.band.lower := by
    rw [Box.moment, Box.mass, mul_assoc, ← mul_sub]
    exact mul_nonneg B.pos.le (sub_nonneg.mpr B.band.lower_estimate)
  have l := ht.rate_lower hc rc
  have u := ht.quotient_rate_lower hc rc
  rw [hr] at l u
  calc
    _ ≤ t.mult * (B.moment - B.mass * B.band.lower) := by
      rw [abs_le]
      constructor
      · linarith only [l, mul_nonneg (sub_nonneg.mpr h1) b]
      · linarith only [u, mul_nonneg h0 b]
    _ = t.mult * B.age * (B.band.moment - B.band.len * B.band.lower) := by
      rw [Box.moment, Box.mass]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left B.band.moment_sub_le (mul_nonneg ht.mult_pos.le B.pos.le)

lemma rate_uniform (B : Box L) (c : ∀ I, t.CutFam (B.withBand I)) (r : ℝ)
    (hc : ∀ I ≤ B.band, (c I).Invariant)
    (hr : ∀ I ≤ B.band, (c I).Rational)
    (rank : ∀ I ≤ B.band, R.rank (c I 0).obj = r * (B.withBand I).mass)
    (res : ∀ I ≤ B.band, (t.resG B (B.withBand I) 0).push (c I 0) ≤ c B.band 0) :
    (c B.band).rate = r * B.moment := by
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  refine B.band.nonpos_of_refine (t.mult * B.age) fun s hs => ?_
  have e : (c B.band).rate = ∑ I ∈ s, (c I).rate := by
    refine ht.rate_split (w := 0) hs _ (hc _ le_rfl) c (fun _ hi => hc _ (hs.bound hi))
      (fun _ hi => hr _ (hs.bound hi)) ?_
    symm
    refine eq_of_le_of_rk_ge (Finset.sup_le fun _ hi => res _ (hs.bound hi)) (le_of_eq ?_)
    symm
    refine (ht.subdiv_rank hs (fun I ↦ c I 0)).trans (Eq.trans ?_ (rank _ le_rfl).symm)
    change _ = r * B.mass
    rw [← subdiv_mass hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ hi => rank _ (hs.bound hi)
  rw [e, ← subdiv_moment hs, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun I hi => ?_)
  have k := hs.bound hi
  exact ht.rate_error (hc I k) (hr I k) (rank I k)

lemma structured' : t.Structured where
  runsAt_deg := ht.runsAt_deg
  period_indep hh := ht.period_indep hh
  resG_subdivide w := ht.resG_subdivide w
  resR_subdivide w _ hs p := ht.resR_subdivide w hs p
  runs := ht.runs
  rate_split hs c hc _ d hd rd sp := ht.rate_split hs c hc d hd rd sp
  runs_uniform B c r hc hr rank res := by
    rw [← ht.rate_uniform B c r hc hr rank res]
    exact ht.runs (hc _ le_rfl) (hr _ le_rfl)

end Valid

theorem StructureAPI.proved : StructureAPI := ⟨Valid.structured'⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
