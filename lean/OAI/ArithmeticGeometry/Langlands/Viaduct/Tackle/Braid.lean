module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Tackle.Layer
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Modification
public import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCharge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.FlagProduct
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import OAI.ArithmeticGeometry.Langlands.Viaduct.Tackle.Exchange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PatchDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-!
# One local modification and its centered gain

Specialize a uniformly spaced flag at one prime, giving a lattice in the
corresponding window. `stamp.gain` is the intersection rank
of a strip with this lattice, minus a fixed rate times rank of input.

For fresh bills, patch to combine gains into a modified degree and apply
`Exchange` to bound the product cost.

Supports 05/projection ret:additive (Local modifications). Uses absolute ranks.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Tackle

open NumberTheory.Langlands

open Carrier ArithmeticIntersections Arith

def span (b : Bill) (k : ℕ) : ℝ := k * b.d

lemma span_nonneg (b : Bill) (k : ℕ) : 0 ≤ span b k :=
  mul_nonneg (Nat.cast_nonneg _) b.pos.le

variable {R : Arith} (P : PrimePlaces R) [Fact P.Valid]

local instance specGood (p : Nat.Primes) : (P.spec p).Good :=
  (Fact.out : P.Valid).spec (Set.mem_univ p)

private lemma wt (p : Nat.Primes) : (P.place p).weight = 1 :=
  (Fact.out : P.Valid).weight (Set.mem_univ p)

variable [Full R] {V T : R.Bundle} {k l : ℕ}
section

variable (b : Bill) (f : Stair V.Cut k)

def braid : (P.place b.p).Lat V :=
  ((P.spec b.p).prism V).send (f.score.scale b.d)

private lemma scale_range : (f.score.scale b.d).InRange 0 (span b k) := by
  rw [span, mul_comm (k : ℝ)]
  simpa only [mul_zero] using f.range.scale b.pos.le

lemma braid_tensor (g : Stair T.Cut l) :
    braid P b (f.tensor (team V T) g) = (braid P b f).tensor (braid P b g) := by
  unfold braid
  rw [Stair.score_tensor, ← IndepPair.tensor_scale]
  exact ((P.spec b.p).flagProduct V T
    (scale_range b f).bounded (scale_range b g).bounded).symm

private lemma sent :
    ((P.spec b.p).prism V).Sends (f.score.scale b.d) (braid P b f) :=
  Prism.sends_bounded _ (scale_range b f).bounded

private lemma low : 0 ≤ braid P b f := by
  simpa only [shift_zero] using ((sent P b f).bounds (scale_range b f)).1

def stamp : Stamp R where
  gain {V} {k} B F := centered ((P.spec B.p).prism V) (braid P B F) (span B k)

lemma d_braid (x : V.Cut) :
    (braid P b f).form.d x = V.d x +
      ↑((stamp P).gain b f x + span b k / 2 * rk x) := by
  obtain ⟨l,h⟩ := (sent P b f).bounds (scale_range b f)
  rw [(P.spec b.p).d_lat (span_nonneg b k) _ _ _ l h,
    wt, mul_zero, sub_zero, one_mul,
    ← (P.spec b.p).strip_prism V (span_nonneg b k)]
  simp only [stamp, centered, J, sub_add_cancel]

lemma lip (x y : V.Cut) :
    |(stamp P).gain b f x - (stamp P).gain b f y| ≤ 2 * splitLen P b.p (k * b.d) x y := by
  refine le_trans (centered_sub _ _ (span_nonneg b k) _ _) ?_
  rw [strip_distance _ _ (wt P _) (span_nonneg b k)]
  change splitLen P b.p (k * b.d) x y / 2 ≤ _
  have h : 0 ≤ splitLen P b.p (k * b.d) x y := dist_nonneg
  linarith

def lengths (x : V.Cut) (i : ℕ) : ℝ :=
  J ((P.spec b.p).prism V) (braid P b f) x (span b i)

private lemma layer (x : V.Cut) (i : ℕ) :
    let y := f.rung (i+1)
    let c := lengths P b f x (i+1) - lengths P b f x i
    b.d * rk (y ⊓ x) ≤ c ∧ c ≤ meetLen P b.p b.d y x := by
  have step : span b (i+1) - span b i = b.d := by simp only [span]; push_cast; ring
  have dur : span b i ≤ span b (i+1) := sub_nonneg.mp (step.ge.trans' b.pos.le)
  have lower : f.rung (i+1) ≤ (f.score.scale b.d).ge (span b (i+1)) := by
    rw [Score.ge_scale _ b.pos, span, mul_div_cancel_right₀ _ b.pos.ne', ← f.rung_eq]
  have upper : (f.score.scale b.d).gt (span b i) ≤ f.rung (i+1) := by
    rw [Score.gt_scale _ b.pos, span, mul_div_cancel_right₀ _ b.pos.ne']
    refine iSup₂_le fun s h => ?_
    rw [Stair.ge_score]
    exact f.anti (Nat.lt_ceil.mpr h)

  have h := band _ _ (sent P b f) (low P b f) (span_nonneg b i) dur x _ lower upper
  rw [strip_overlap _ _ (wt P _) b.pos.le step, step] at h
  exact h

private lemma gain_eq (x : V.Cut) :
    (stamp P).gain b f x =
      (∑ i ∈ Finset.range k, (lengths P b f x (i+1) - lengths P b f x i)) -
        b.d * (k / 2 : ℝ) * rk x := by
  have z : lengths P b f x 0 = 0 := by
    rw [lengths, span, Nat.cast_zero, zero_mul, J_zero _ _ (low P b f), Place.Lat.rank_zero]
  rw [Finset.sum_range_sub, z, sub_zero, ← mul_div_assoc, mul_comm b.d]
  rfl

lemma upper (x : V.Cut) :
    (stamp P).gain b f x ≤
      (∑ i ∈ Finset.range k, meetLen P b.p b.d (f.rung (i+1)) x)
        - b.d * (k / 2 : ℝ) * rk x := by
  rw [gain_eq]
  exact sub_le_sub (Finset.sum_le_sum fun i _ => (layer P b f x i).2) le_rfl

lemma lower (x : V.Cut) :
    b.d * ((∑ i ∈ Finset.range k, rk (f.rung (i+1) ⊓ x)) - (k / 2 : ℝ) * rk x)
      ≤ (stamp P).gain b f x := by
  rw [gain_eq, mul_sub, Finset.mul_sum, ← mul_assoc]
  exact sub_le_sub (Finset.sum_le_sum fun i _ => (layer P b f x i).1) le_rfl

end

section Patch

variable {ι : Type} {s : Finset ι} {b : ι → Bill}
  (hb : Fresh s b) (f : ι → Stair V.Cut k) (g : ι → Stair T.Cut l)

omit [Full R] in
private lemma coprime (h : Fresh s b) :
    (s : Set ι).Pairwise fun i j => (P.place (b i).p).Coprime (P.place (b j).p) :=
  fun _ hi _ hj n => (Fact.out : P.Valid).coprime (Set.mem_univ _) (Set.mem_univ _)
    (fun e => n (h hi hj e))

private def strike (s : Finset ι) (b : ι → Bill) (k : ℕ) :=
  ∑ i ∈ s, span (b i) k / 2

private lemma strike_add : strike s b (k+l) = strike s b k + strike s b l := by
  simp [strike, span, add_mul, add_div, Finset.sum_add_distrib]

private def patch (s : Finset ι) (b : ι → Bill) (f : ι → Stair V.Cut k) : Form V.gen :=
  V.patch (fun i => P.place (b i).p) (fun i => braid P (b i) (f i)) s

include hb

private lemma tensor :
    patch P s b (fun i => (f i).tensor (team V T) (g i)) =
      (patch P s b f).tensor (patch P s b g) := by
  simp only [patch, braid_tensor]
  apply Bundle.patch_tensor
  exact coprime P hb

private lemma exchange :
    Exchange ((stamp P).gains s b f) (strike s b k) (patch P s b f) := by
  intro x
  rw [patch, ← Bundle.d_form, Stamp.gains, strike, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply V.d_patch _ (coprime P hb)
  intro i _
  rw [Bundle.d_form]
  exact d_braid P _ _ _

end Patch

lemma sound : (stamp P).Sound P where
  lower _ := lower P
  upper _ := upper P
  lip _ := lip P
  venue _ _ _ _ hb _ f := (exchange P hb f).venue
  accepts _ _ _ _ hb _ _ f g := by
    apply (exchange P hb f).accepts (exchange P hb g)
    rw [← tensor P hb, ← strike_add]
    exact exchange P hb _

end OAI.ArithmeticGeometry.Langlands.Viaduct.Tackle
