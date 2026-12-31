module

public import OAI.NumberTheory.Langlands.RankedLimit
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stability of argmax under perturbation on a rank interval

Near optimizers, with a vanishing rank perturbation much larger than the error,
converge to the extremal optimizer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ArgStability

open Filter Topology

variable {L : Type} [Lattice L] [Ranked L]

def Near (f : L → EReal) (a b : L) (t e : ℝ) (x : L) : Prop :=
  x ∈ Set.Icc a b ∧ ∀ y ∈ Set.Icc a b, f y ≤ f x + ↑(t * (rk x - rk y) + e)

def δ (n : ℕ) : ℝ := (1 / 2)^n

lemma δ_pos (n : ℕ) : 0 < δ n := pow_pos (by norm_num) _

def Opt (f : L → EReal) (a b : L) : Set L :=
  {x ∈ Set.Icc a b | ∀ y ∈ Set.Icc a b, f y ≤ f x}

variable [MetricSpace L]

structure Regular (f : L → EReal) (a b : L) : Prop where
  usc : UpperSemicontinuousOn f (Set.Icc a b)
  ne_top (x) : f x ≠ ⊤
  finite : ∃ x ∈ Set.Icc a b, f x ≠ ⊥
  supermod : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
    f x + f y ≤ f (x ⊔ y) + f (x ⊓ y)

namespace Regular

variable {f : L → EReal} {a b x y : L} (h : Regular f a b)
variable {t u e d : ℝ}

include h

lemma ne_bot (hx : Near f a b t e x) : f x ≠ ⊥ := by
  obtain ⟨w, hw, fw⟩ := h.finite
  exact (EReal.add_ne_bot_iff.mp (ne_bot_of_le_ne_bot fw (hx.2 w hw))).1

lemma cancel (hx : Near f a b t e x) : AddLECancellable (f x) := by
  rw [← EReal.coe_toReal (h.ne_top x) (h.ne_bot hx)]
  exact EReal.addLECancellable_coe _

lemma exchange (hx : Near f a b t e x) (hy : Near f a b u d y) :
    (t - u) * gap y x ≤ e + d := by
  have H := (h.supermod x hx.1 y hy.1).trans
    (add_le_add (hx.2 (x ⊔ y) ⟨le_sup_of_le_left hx.1.1, sup_le hx.1.2 hy.1.2⟩)
      (hy.2 _ ⟨le_inf hx.1.1 hy.1.1, inf_le_of_left_le hx.1.2⟩))
  rw [add_add_add_comm, ← EReal.coe_add] at H
  have HH := EReal.coe_nonneg.mp (((h.cancel hx).add (h.cancel hy))
    ((add_zero _).le.trans H))
  rw [inf_comm] at HH
  rw [show rk x - rk (x ⊔ y) = -gap y x by rw [gap_eq, sup_comm, neg_sub],
    ← gap] at HH
  linarith

variable [RankMetric L] {xs : ℕ → L}

private lemma cauchy (hs : ∀ n, Near f a b (δ n) (δ n^2) (xs n)) : CauchySeq xs := by
  have step (n) : δ (n+1) = δ n / 2 := by simp [δ, pow_succ, div_eq_mul_inv]
  have stepDist (n) :
      dist (xs n) (xs (n+1)) ≤
        rk (xs n) + 10 * δ n - (rk (xs (n+1)) + 10 * δ (n+1)) := by
    have he := h.exchange (hs n) (hs (n+1))
    rw [step] at he
    have hg : gap (xs (n+1)) (xs n) ≤ 5 * δ n / 2 :=
      le_of_mul_le_mul_left (by linarith only [he]) (δ_pos n)
    rw [dist_eq_rdist, rdist, gap, inf_comm, step]
    unfold gap at *
    linarith
  apply cauchySeq_of_summable_dist
  refine summable_of_sum_range_le (c := rk (xs 0) + 10 * δ 0 - rk a)
    (fun _ => dist_nonneg) fun n => (Finset.sum_le_sum fun i _ => stepDist i).trans ?_
  rw [Finset.sum_range_sub' (fun i => rk (xs i) + 10 * δ i)]
  linarith [rk_mono (hs n).1.1, δ_pos n]

variable [RankCC L]

lemma greatest (hs : ∀ n, Near f a b (δ n) (δ n^2) (xs n)) :
    ∃ x, IsGreatest (Opt f a b) x ∧ Tendsto xs atTop (𝓝 x) := by
  obtain ⟨x,hx,ht⟩ := isComplete_Icc_rk a b (map xs atTop) (h.cauchy hs)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall fun n => (hs n).1)))
  change Tendsto xs _ _ at ht
  have hw := tendsto_nhdsWithin_iff.mpr ⟨ht, .of_forall fun n => (hs n).1⟩
  have hz : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨x, ⟨⟨hx, fun y hy => ?_⟩, fun y hy => ?_⟩, ht⟩
  · by_contra! hy'
    obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real hy'
    apply hc'.not_ge
    have he : Tendsto (fun n => (↑(c + (δ n * (rk (xs n) - rk y) + δ n^2)) : EReal))
        atTop (𝓝 ↑c) := EReal.tendsto_coe.mpr (by
      simpa using tendsto_const_nhds (x := c) |>.add
        ((hz.mul (((continuous_rk.tendsto x).comp ht).sub_const (rk y))).add (hz.pow 2)))
    refine ge_of_tendsto he ?_
    filter_upwards [hw.eventually (h.usc x hx _ hc)] with n hn
    rw [EReal.coe_add]
    exact ((hs n).2 y hy).trans (add_le_add hn.le le_rfl)
  · have hc : Tendsto (fun n => gap y (xs n)) atTop (𝓝 (gap y x)) :=
      (continuous_gap.tendsto _).comp (tendsto_const_nhds.prodMk_nhds ht)
    refine gap_nonpos.mp (le_of_tendsto_of_tendsto' hc hz fun n => ?_)
    have hu : Near f a b 0 0 y := ⟨hy.1, by simpa using hy.2⟩
    have he := h.exchange (hs n) hu
    rw [sub_zero, add_zero, pow_two] at he
    exact le_of_mul_le_mul_left he (δ_pos n)

open OrderDual

lemma least (hs : ∀ n, Near f a b (-(δ n)) (δ n^2) (xs n)) :
    ∃ x, IsLeast (Opt f a b) x ∧ Tendsto xs atTop (𝓝 x) := by
  have e : Set.Icc (toDual b) (toDual a) = (Set.Icc a b : Set L) := Set.ext fun _ => and_comm
  have hd : Regular f (toDual b) (toDual a) (L := Lᵒᵈ) :=
    { usc := by rw [e]; exact h.usc
      ne_top := h.ne_top
      finite := by rw [e]; exact h.finite
      supermod := by rw [e]; exact fun x hx y hy => (h.supermod x hx y hy).trans_eq (add_comm ..) }
  have hsd (n) : Near f (toDual b) (toDual a) (δ n) (δ n^2) (xs n) (L := Lᵒᵈ) := by
    erw [Near,e]; refine ⟨(hs n).1, fun y hy => ?_⟩
    let z := ofDual y
    change f z ≤ f (xs n) + ↑(δ n * (rk (toDual (xs n)) - rk (toDual z)) + δ n^2)
    rw [show δ n * (rk (toDual (xs n)) - rk (toDual z)) = -δ n * (rk (xs n) - rk z)
      by rw [rk_toDual, rk_toDual]; ring]
    exact (hs n).2 z hy
  have hb := hd.greatest hsd
  unfold Opt at hb
  rw [e] at hb
  exact hb

end Regular

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ArgStability
