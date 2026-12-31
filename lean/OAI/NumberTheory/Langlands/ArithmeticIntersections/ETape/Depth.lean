module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.API
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Structured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpIntervals
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
## Depth law derivation
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open Arith Filter
open scoped Ac Topology

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

public lemma upper_nonneg (B : Box L) (p) {s} (h : 0 ≤ s) : 0 ≤ B.upperDepth p s :=
  mul_nonneg (add_nonneg h (mul_nonneg B.pos.le (logPrime_pos p).le)) B.band.upper_pos.le

namespace Valid

variable (ht : t.Valid)
include ht

lemma slopes (B : Box L) (p) {a r : ℝ} (h : ∀ u : ℝ, u ≤ 0 →
    0 ≤ B.lowerDepth p (0-u) → 0 ≤ B.upperDepth p (0-u) →
    (0-u) * a ∈ Set.Icc ((P.place p).weight * B.lowerDepth p (0-u) * r)
      ((P.place p).weight * B.upperDepth p (0-u) * r)) :
    r * B.band.lower ≤ a ∧ a ≤ r * B.band.upper := by
  refine ⟨ht.lower_slope B p (fun u hu hd =>
    (h u hu hd (upper_nonneg B p (sub_nonneg.mpr hu))).1),
    slope_cmp (B.age * logPrime p * B.band.upper * r) (fun x hx => ?_)⟩
  have hu := neg_nonpos.mpr hx
  have k := (h (-x) hu (mul_nonneg (le_max_right ..) B.band.lower_pos.le)
    (upper_nonneg B p (sub_nonneg.mpr hu))).2
  rw [ht.places.weight (Set.mem_univ p), Box.upperDepth, zero_sub, neg_neg] at k
  linarith only [k]

public lemma depth_of_upper
    (up : ∀ p B {u w}, u ≤ w →
      (P.place p).CapturesLoss (t.radS p B u w) (B.upperDepth p (w-u))) :
    t.DepthLaws := by
  refine ⟨up, ?_, ?_, ?_⟩
  · intro B c d ic rc id rd h
    let p : Nat.Primes := default
    refine ht.slopes B p fun u hu lo hi => ?_
    have b := Place.interval_bounds (rd 0) (rd u) (rc 0) (rc u) h
      (ht.sharp p B hu).generic (id.pull ht.toLaws p hu) (ic.pull ht.toLaws p hu)
      (ht.lower p B hu) (up p B hu) lo hi
    have e : (0-u) * (d.rate - c.rate) = d.deg u - c.deg u - (d.deg 0 - c.deg 0) := by
      linarith only [(ht.runs ic rc).diff u 0, (ht.runs id rd).diff u 0]
    rw [e]; exact b
  · intro B c ic rc
    let p : Nat.Primes := default
    refine ht.slopes B p fun u hu lo hi => ?_
    have i := (ht.sharp p B hu).generic
    have k := ic.pull ht.toLaws p hu
    have e : (0-u) * c.rate = c.deg u - c.deg 0 := by linarith only [(ht.runs ic rc).diff u 0]
    rw [e]
    exact ⟨(ht.lower p B hu).sub_lower (rc 0) (rc u) i k lo,
      (up p B hu).sub_upper (rc 0) (rc u) i k hi⟩
  · intro p B u X
    let s := max (B.mass - u) 0
    let f x := R.rank X.obj * B.upperDepth p x
    have c : Continuous f := by unfold f Box.upperDepth; fun_prop
    apply ge_of_tendsto (EReal.tendsto_coe.mpr ((c.tendsto s).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi s))))
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨m,n⟩ := max_lt_iff.mp (show s < x from hx)
    let w := u + x
    have hw : B.mass < w := by unfold w; linarith only [m]
    have h : u ≤ w := le_add_of_nonneg_right n.le
    let Y := (t.radSG p B u w).pull X
    have neg : (t.S B w).d Y ≤ 0 := by
      rw [← Bundle.d_push _ _ (ht.ev_sat hw)]
      exact (ht.neutral (B.mass_pos.le.trans hw.le)).nonpos _
    have i := ht.radSG_iso p B h
    have rk : R.rank Y.obj = R.rank X.obj :=
      ((len R.G).sb_push_monic i.monic Y).symm.trans
        (congrArg (len R.G).sb (i.epic.push_pull X))
    refine ((up p B h).d_le (X := Y) (ht.sharp p B h).generic rfl
      (upper_nonneg B p (sub_nonneg.mpr h))).trans ?_
    rw [rk, ht.places.weight (Set.mem_univ p), one_mul, mul_comm, add_sub_cancel_left]
    exact (add_le_add_left neg _).trans_eq (zero_add _)

end Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
