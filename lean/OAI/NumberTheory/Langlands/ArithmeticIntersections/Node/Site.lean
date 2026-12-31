module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Receiver
import OAI.NumberTheory.Langlands.LMS.LimitSolar
import OAI.NumberTheory.Langlands.BTGaussian
import OAI.NumberTheory.Langlands.ChainSubgaussian

/-!
# Sample purity and tightness calculations

Eligibility is sufficient for strong reception thanks to uniform
subgaussian tails; scalar bounds also suffice. At sites, all
strongly received points even have chopped tails uniformly small.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open _root_.MeasureTheory ProbabilityTheory Filter Meters LMS
open scoped Topology SG

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]

private theorem rebase_pure {S T : LMS C} [S.Pure] {p : S.Section}
    (f : LMS.Resize p 1 T) : T.Pure where
  centered {A} y hy := by
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [f.rk_eq, one_mul] at hy
    rw [LMS.Centered, ← f.map_mul, f.dist_zero, f.dist_zero, p.mul,
      one_mul, one_mul, S.dist_mul_sq_of_pure, hy]
    ring

open scoped NNReal

private theorem tails_gauss (D : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 ≤ t ∧ ∀ v : ℝ≥0, v ≤ D → excTail (gaussianReal 0 v) t < ε := by
  let t := 12 * Real.exp (D / 2 : ℝ) / ε ^ 2 + 1
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t, ht.le, fun v hv => ?_⟩
  have h : HasSubgaussianMGF id D (gaussianReal 0 v) := by
    refine ⟨integrable_exp_mul_gaussianReal, fun s => ?_⟩
    rw [mgf_id_gaussianReal]
    dsimp only
    rw [zero_mul, zero_add]
    gcongr
  have hb := Gaussian.tail_le_of_subgaussian h ht zero_lt_one
  simp only [one_pow, mul_one] at hb
  by_contra! hn
  suffices excTail (gaussianReal 0 v) t ^ 2 < ε ^ 2 from
    this.not_ge (pow_le_pow_left₀ hε.le hn _)
  refine lt_of_mul_lt_mul_left (hb.trans_lt ?_) ht.le
  exact (div_lt_iff₀ (by positivity : 0 < ε ^ 2)).mp (lt_add_one _)

open Raw
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

namespace Receiver

variable (H : Receiver R i) {a : P.Table} {A : Row L.cat}

theorem site_pure (sound : P.Sound) (e) : (H.site e).Pure := by
  have (j : P.Ix i) : (H.S j).Pure :=
    letI : j.src.Pure := sound.pure ..
    rebase_pure (H.f j)
  exact (H.lim e).pure

private theorem dist_ref (x : P.Data i a) (j) :
    dist (H.f j (x j)) 0 = dist (j.ref _) (x j) := by
  rw [Resize.dist_zero, one_mul, dist_comm]

private theorem tail_ref (x : P.Data i a) (j) {t} (ht : 0 ≤ t) :
    tail₂ (H.f j (x j)) 0 t = tail₂ (j.ref _) (x j) t := by
  have hc : chop 0 (H.f j (x j)) t = H.f j (chop (j.ref _) (x j) t) := by
    simp only [chop, Resize.map_sup, Resize.map_inf, Resize.map_shift, Resize.map_center, one_mul]
  rw [tail₂_comm, ← dist_chop_self _ _ ht, hc,
    Resize.dist_eq, one_mul, dist_chop_self _ _ ht]


theorem eligible {s} (x : P.Draft i s) (hx : P.Eligible x) :
    ∃ u, H.Rx (R.sensor s) x u := by
  obtain ⟨D, h⟩ := hx
  refine H.receive _ _ fun e => ?_
  have h' := (seed_tendsto e).eventually h.eventually
  constructor
  · use √D
    filter_upwards [h'] with r hr
    rw [signals, dist_ref]
    exact Real.le_sqrt_of_sq_le hr.1
  · intro ε hε
    obtain ⟨t, ht, hb⟩ := tails_gauss D.toNNReal hε
    refine ⟨t, ht, ?_⟩
    filter_upwards [h'] with r hr
    rw [signals, tail_ref _ _ _ ht, ← excTail_displacement _ _ ht, hr.2]
    exact hb _ (Real.toNNReal_le_toNNReal hr.1)

theorem scalar (ha : R.Rep a A) (x : P.Data i a) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ᶠ j in P.big i, shift (j.ref _) (-t) ≤ x j ∧ x j ≤ shift (j.ref _) t) :
    ∃ u, H.Rx ha x u := by
  refine H.receive _ _ fun e => ?_
  have h' := (seed_tendsto e).eventually h
  constructor
  · use |-t - t|
    filter_upwards [h'] with r hr
    rw [signals, dist_ref]
    refine (BTMetric.dist_le_of_mem_Icc ?_ hr).trans ?_
    · constructor
      · exact (shift_mono_right _ (neg_nonpos.mpr ht)).trans_eq (shift_zero _)
      · exact (shift_zero _).symm.trans_le (shift_mono_right _ ht)
    · simp [BTMetric.dist_shift_shift_self]
  · intro ε hε
    refine ⟨t, ht, ?_⟩
    filter_upwards [h'] with r hr
    rw [signals, tail_ref _ _ _ ht, tail₂_eq_zero.mpr ⟨le_shift_iff.mpr hr.1, hr.2⟩]
    exact hε

variable {H} {x : P.Data i a} {u : H.Points A} {ha : R.Rep a A}

theorem Rx.tail (hx : H.Rx ha x u) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, ∀ e, dist (u e) (chop 0 (u e) t) ≤ ε := by
  let g (n : ℕ) e := tail₂ 0 (u e) n
  have h (n : ℕ) : Reads (fun j =>
      dist (chop 0 (H.f j (x j)) n) (H.f j (x j))) (g n) := by
    intro e
    dsimp only [g]
    rw [← dist_chop_self _ _ (Nat.cast_nonneg n)]
    exact ((BT.Limit.Strong.zero _).chop (hx e).rep (Nat.cast_nonneg n)).tendsto_dist (hx e)
  have hm e : Antitone (fun n => g n e) :=
    (tail₂_antitone ..).comp_monotone Nat.mono_cast
  have hs e : ∃ n, g n e ≤ ε / 2 := by
    have hlim : Tendsto (fun n => g n e) atTop (𝓝 0) :=
      (tendsto_tail₂ ..).comp tendsto_natCast_atTop_atTop
    exact (hlim.eventually (ge_mem_nhds (half_pos hε))).exists
  obtain ⟨n, hn⟩ := Reads.uniform h hm (half_lt_self hε) hs
  refine ⟨n, fun e => ?_⟩
  rw [dist_comm, dist_chop_self _ _ (Nat.cast_nonneg n)]
  exact hn e

end Receiver
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
