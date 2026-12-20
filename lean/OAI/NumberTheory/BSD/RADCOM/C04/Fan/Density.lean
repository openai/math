module
import Mathlib.MeasureTheory.Order.Group.Lattice
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Rank
public import OAI.NumberTheory.BSD.RADCOM.RatReal
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Density in depth

* For infinite labels and any valuation on the interval: continuity
  in rank distance. In the strict case either side approximates in order,
  so order against a packet can be tested at rational depths.
* Stability criteria: enough to test open rational depths.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Set Filter
open scoped Topology

variable {L Λ : Type*} [Lattice L] {lo hi u : L} {r : L → ℝ}
variable {a t : ℝ} {P : Λ → ℝ → L}

theorem ratSeqUp {x y : ℝ} (h : x < y) :
    ∃ q : ℕ → ℝ, StrictMono q ∧ (∀ n, q n ∈ Ioo x y) ∧
      (∀ n, RatReal (q n)) ∧ Tendsto q atTop (𝓝 y) := by
  obtain ⟨u, hu, hb, ht⟩ := Real.exists_seq_rat_strictMono_tendsto y
  obtain ⟨k,hk⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds h))
  exact ⟨_, fun _ _ h => Rat.cast_strictMono (hu (Nat.add_lt_add_right h k)),
    fun n => ⟨hk _ (Nat.le_add_left ..), hb _⟩, fun _ => RatReal.cast _,
    ht.comp (tendsto_add_atTop_nat k)⟩

theorem ratSeqDown {x y : ℝ} (h : x < y) :
    ∃ q : ℕ → ℝ, StrictAnti q ∧ (∀ n, q n ∈ Ioo x y) ∧
      (∀ n, RatReal (q n)) ∧ Tendsto q atTop (𝓝 x) := by
  obtain ⟨u, hu, hb, ht⟩ := Real.exists_seq_rat_strictAnti_tendsto x
  obtain ⟨k,hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds h))
  exact ⟨_, fun _ _ h => Rat.cast_strictMono (hu (Nat.add_lt_add_right h k)),
    fun n => ⟨hb _, hk _ (Nat.le_add_left ..)⟩, fun _ => RatReal.cast _,
    ht.comp (tendsto_add_atTop_nat k)⟩

namespace IsFan

variable (h : IsFan lo hi a P)
include h

theorem stable_of_gap_rat (hr : IsStrictOn lo hi r) (hu : u ∈ Icc lo hi)
    (bd : ∀ i, ∀ t ∈ Ioo 0 a, RatReal t →
      rankGap r u (P i t) ≤ (r u - r lo) * (t / a)) :
    FanStable lo hi a P u := by
  apply h.stable_of_gap hr hu
  intro i t ht
  obtain he|hlt := ht.2.eq_or_lt
  · rw [he, h.full, div_self h.pos.ne', mul_one, rankGap_of_ge _ hu.1]
  obtain ⟨q,_,hq,trat,tq⟩ := ratSeqDown hlt
  apply ge_of_tendsto' (tendsto_const_nhds.mul (tq.div_const a))
  intro n
  exact (hr.gap_mono hu (h.mem i t) hu (h.mem i _) le_rfl (h.anti i (hq n).1.le)).trans
    (bd i _ ⟨ht.1.trans_lt (hq n).1, (hq n).2⟩ (trat n))

theorem stable_of_inf_rat (hr : IsStrictOn lo hi r) (hu : u ∈ Icc lo hi)
    (bd : ∀ i, ∀ t ∈ Ioo 0 a, RatReal t →
      (r u - r lo) * (1 - t / a) ≤ r (u ⊓ P i t) - r lo) :
    FanStable lo hi a P u := by
  apply h.stable_of_gap_rat hr hu
  intro i t ht rt
  rw [rankGap]
  linarith only [bd i t ht rt]

variable [Infinite Λ]

theorem stable_of_sup_rat (hr : IsStrictOn lo hi r) (hu : u ∈ Icc lo hi)
    (bd : ∀ i, ∀ t ∈ Ioo 0 a, RatReal t →
      (r hi - r u) * (t / a) ≤ r hi - r (u ⊔ P i t)) :
    FanStable lo hi a P u := by
  apply h.stable_of_gap_rat hr hu
  intro i t ht rt
  rw [hr.gap_eq_sup hu (h.mem i t)]
  linarith only [bd i t ht rt, h.rank hr.toIsValOn i (Ioo_subset_Icc_self ht)]

section val

variable (hr : IsValOn lo hi r)
include hr

theorem continuous_rank (i) : Continuous (fun t => r (P i t)) := by
  have he : (fun t => r (P i t)) =
      fun t => r hi - (r hi - r lo) * (min (max t 0) a / a) :=
    funext fun t => by rw [← h.rank_clip hr i t, sub_sub_cancel]
  rw [he]
  exact continuous_const.sub (continuous_const.mul
    (((continuous_id.max continuous_const).min continuous_const).div_const _))

omit [Infinite Λ] in
theorem dist_abs (i) (s t) :
    rankDist r (P i s) (P i t) = |r (P i s) - r (P i t)| := by
  rcases le_total s t with hle|hle
  · rw [rankDist_comm, rankDist_of_le _ (h.anti i hle),
      abs_of_nonneg (sub_nonneg.mpr (hr.mono (h.mem ..) (h.mem ..) (h.anti i hle)))]
  · rw [rankDist_of_le _ (h.anti i hle), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hr.mono (h.mem ..) (h.mem ..) (h.anti i hle)))]

theorem tendsto_dist (i) {α : Type*} {f : α → ℝ} {l : Filter α}
    (hf : Tendsto f l (𝓝 t)) :
    Tendsto (fun n => rankDist r (P i (f n)) (P i t)) l (𝓝 0) := by
  have ht := tendsto_iff_dist_tendsto_zero.mp (((h.continuous_rank hr i).tendsto t).comp hf)
  simpa only [Function.comp_def, Real.dist_eq, h.dist_abs hr] using ht

theorem continuous_of_dist [PseudoMetricSpace L]
    (hd : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, rankDist r x y = dist x y)
    (i) : Continuous (P i) :=
  continuous_iff_continuousAt.mpr fun t => tendsto_iff_dist_tendsto_zero.mpr <|
    (h.tendsto_dist hr i tendsto_id).congr'
      (Eventually.of_forall fun s => hd _ (h.mem i s) _ (h.mem i t))

end val

variable (hr : IsStrictOn lo hi r)
include hr

/-- For any real depth t, the criterion uses rational depths strictly
between 0 and the span, strictly to the left of t. -/
theorem le_packet_of_rat {i} (hu : u ≤ hi)
    (hle : ∀ s ∈ Ioo 0 a, RatReal s → s < t → u ≤ P i s) :
    u ≤ P i t := by
  rcases le_or_gt t 0 with ht|ht
  · rw [h.of_nonpos i ht]
    exact hu
  obtain ⟨q,_,hq,hqr,tq⟩ := ratSeqUp (lt_min ht h.pos)
  have hq' (n) := lt_min_iff.mp (hq n).2
  have hvt : P i t ⊔ u ∈ Icc lo hi :=
    ⟨(h.lo_le i t).trans le_sup_left, sup_le (h.le_hi i t) hu⟩
  refine le_sup_right.trans ((hr.eq_of_le (h.mem i t) hvt le_sup_left ?_).ge)
  conv => rhs; rw [← h.min_span i t]
  refine ge_of_tendsto' (((h.continuous_rank hr.toIsValOn i).tendsto _).comp tq) fun n =>
    hr.mono hvt (h.mem i (q n)) <| sup_le (h.anti i (hq' n).1.le) <|
      hle _ ⟨(hq n).1, (hq' n).2⟩ (hqr n) (hq' n).1

theorem packet_le_of_rat {i} (hu : lo ≤ u)
    (hle : ∀ s ∈ Ioo 0 a, RatReal s → t < s → P i s ≤ u) :
    P i t ≤ u := by
  rcases le_or_gt a t with ht|ht
  · rw [h.of_full_le i ht]
    exact hu
  obtain ⟨q,_,hq,hqr,tq⟩ := ratSeqDown (max_lt ht h.pos)
  have hq' (n) := max_lt_iff.mp (hq n).1
  have hvt : P i t ⊓ u ∈ Icc lo hi :=
    ⟨le_inf (h.lo_le i t) hu, inf_le_left.trans (h.le_hi i t)⟩
  refine (hr.eq_of_le hvt (h.mem i t) inf_le_left ?_).ge.trans inf_le_right
  conv => lhs; rw [← h.posPart i t]
  exact le_of_tendsto' (((h.continuous_rank hr.toIsValOn i).tendsto _).comp tq) fun n =>
    hr.mono (h.mem i (q n)) hvt <| le_inf (h.anti i (hq' n).1.le) <|
      hle _ ⟨(hq' n).2, (hq n).2⟩ (hqr n) (hq' n).1

end IsFan

open OAI.NumberTheory.HeckeWeil.AR in
theorem IsFan.continuous_packet {K : Type*} [RankLat K] [Infinite Λ]
    {lo hi : K} {P : Λ → ℝ → K} (h : IsFan lo hi a P) (i) :
    Continuous (P i) := by
  have hr := IsValOn.ofLen h.le
  exact h.continuous_of_dist hr (fun x hx y hy => (hr.dist_eq_gap hx hy).trans
    (dist_eq_d1 x y).symm) i

end OAI.NumberTheory.BSD.RADCOM
