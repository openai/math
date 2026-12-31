module

import Mathlib.Analysis.Real.Cardinality
public import OAI.ArithmeticGeometry.Langlands.FF.Extend.Ultra.UltraField
public import OAI.ArithmeticGeometry.Langlands.FF.Extend.Homogeneous

/-!
# Richness of the norm-ultrapower
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.Extend.Ultra

open Filter Topology

open Filter Topology Cardinal

variable {K : Type} [NormedField K]


private lemma ball (y : ℕ → FieldOver K) (r : ℕ → ℝ)
    (h : ∀ k, ∃ z, ∀ i ≤ k, dist z (y i) ≤ r i) :
    ∃ z, ∀ i, dist z (y i) ≤ r i := by
  classical
  choose y' hy using fun i => surj (y i)
  obtain ⟨ε, -, he, ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let P (n k : ℕ) := ∃ z, ∀ i ≤ k, dist z (ev n (y' i)) < r i + ε k
  have H (k : ℕ) : ∀ᶠ n in U, k ≤ n ∧ P n k := by
    obtain ⟨z,hz⟩ := h k
    obtain ⟨z,rfl⟩ := surj z
    have : ∀ᶠ n in U, ∀ i ≤ k, dist (ev n z) (ev n (y' i)) < r i + ε k := by
      apply (eventually_all_finite (Set.finite_Iic k)).mpr
      intro i hi
      refine (lim_dist _ _).eventually (gt_mem_nhds ?_)
      rw [hy]
      exact (hz i hi).trans_lt (lt_add_of_pos_right _ (he _))
    filter_upwards [(eventually_ge_atTop k).filter_mono (Ultrafilter.of_le _), this]
      with n hn hn' using ⟨hn, _, hn'⟩
  let k n := Nat.findGreatest (P n) n
  have hP : ∀ᶠ n in U, P n (k n) :=
    (H 0).mono fun _ h => Nat.findGreatest_spec h.1 h.2
  have hk : Tendsto k U atTop := tendsto_atTop.2 fun i =>
    (H i).mono fun _ h => Nat.le_findGreatest h.1 h.2

  let z n := if hp : P n (k n) then hp.choose else 0
  have hz (i) : ∀ᶠ n in U, dist (z n) (ev n (y' i)) ≤ r i + ε (k n) := by
    filter_upwards [hP, tendsto_atTop.mp hk i] with n hp hi
    simpa [z,hp] using (hp.choose_spec i hi).le
  have hb : Bnd z := by
    obtain ⟨a,ha⟩ := bnd (y' 0)
    refine ⟨r 0 + 1 + a, ?_⟩
    filter_upwards [hz 0, ha, (ht.comp hk).eventually (gt_mem_nhds zero_lt_one)]
      with n h1 h2 h3
    exact (norm_le_norm_add_norm_sub (ev n (y' 0)) (z n)).trans (by
      rw [add_comm, ← dist_eq_norm, dist_comm]
      exact add_le_add (h1.trans (add_le_add le_rfl h3.le)) h2)
  refine ⟨q ⟨z,hb⟩, fun i => ?_⟩
  rw [← hy, ← add_zero (r i)]
  exact le_of_tendsto_of_tendsto (lim_dist ..)
    (tendsto_const_nhds.add (ht.comp hk)) (hz i)


instance : CompleteSpace (FieldOver K) := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx => ?_
  obtain ⟨r,-,hr,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose n h using fun i => Metric.cauchySeq_iff.mp hx (r i) (hr i)
  obtain ⟨z,hz⟩ := ball (fun i => x (n i)) r (fun k =>
    ⟨x ((Finset.Iic k).sup n), fun i hi =>
      (h i _ (Finset.le_sup (Finset.mem_Iic.mpr hi)) _ le_rfl).le⟩)
  refine ⟨z, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨i,hi⟩ := (ht.eventually (gt_mem_nhds (half_pos he))).exists
  filter_upwards [eventually_ge_atTop (n i)] with k hk
  apply (dist_triangle _ (x (n i)) _).trans_lt
  rw [dist_comm _ z]
  exact (add_lt_add ((h i k hk _ le_rfl).trans hi) ((hz i).trans_lt hi)).trans_eq
    (add_halves ε)

open IsUltrametricDist
variable [IsUltrametricDist K]


private lemma many
    (density : ∀ a b : ℝ, 0 < a → a < b → ∃ x : K, a < ‖x‖ ∧ ‖x‖ < b)
    (r : ℝ) (hr : 0 < r) :
    ∃ f : ℝ → FieldOver K, (∀ t, ‖f t‖ = r) ∧ ∀ t u, t < u → dist (f t) (f u) = r := by
  obtain ⟨ε,-,he,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have ht' := ht.mono_left (show U ≤ atTop from Ultrafilter.of_le _)
  let a t n := r + ε n * Real.exp t
  choose x hx using fun t n => density (a t n) (a (t+ε n) n)
    (add_pos hr (mul_pos (he n) (Real.exp_pos _)))
    (add_lt_add_right (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (lt_add_of_pos_right _ (he n))) (he n)) _)
  have htend (t) : Tendsto (fun n => ‖x t n‖) U (𝓝 r) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
      (fun n => (hx t n).1.le) (fun n => (hx t n).2.le)
    · simpa using (ht'.mul_const (Real.exp t)).const_add r
    · simpa using (ht'.mul ((ht'.const_add t).rexp)).const_add r
  let z t : Raw K := ⟨x t, show Bnd _ from
    ⟨r+1,(htend t).eventually (ge_mem_nhds (lt_add_one _))⟩⟩

  refine ⟨fun t => q (z t), fun t => tendsto_nhds_unique (lim_norm (z t)) (htend t),
    fun t u h => tendsto_nhds_unique (lim_dist _ _) ((htend u).congr' ?_)⟩
  filter_upwards [(ht'.const_add t).eventually (gt_mem_nhds
    (show t+0 < u by simpa))] with n hn
  have hne : dist (x t n) 0 < dist 0 (x u n) := by
    rw [dist_zero_right, dist_zero_left]
    exact (hx t n).2.trans ((add_lt_add_right (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr hn) (he n)) _).trans (hx u n).1)
  exact ((dist_eq_max_of_dist_ne_dist _ _ _ hne.ne).trans
    ((max_eq_right hne.le).trans (dist_zero_left _))).symm

variable (density : ∀ a b : ℝ, 0 < a → a < b → ∃ x : K, a < ‖x‖ ∧ ‖x‖ < b)
variable {I : Type}
include density

private lemma avoid (small : #I < 𝔠) (b : I → FieldOver K)
    (z : FieldOver K) (r : ℝ) (hr : 0 ≤ r) :
    ∃ y, dist y z ≤ r ∧ ∀ i, r ≤ dist y (b i) := by
  rcases hr.eq_or_lt with rfl | hr
  · exact ⟨z, by simp, fun _ => dist_nonneg⟩
  obtain ⟨f,hf,h⟩ := many density r hr
  by_contra! hbad
  choose i hi using fun t => hbad (f t + z) (by rw [dist_eq_norm, add_sub_cancel_right, hf])
  have ne (t u) (hu : t < u) : i t ≠ i u := by
    intro e
    have lt := (IsUltrametricDist.dist_triangle_max (f t + z) (b (i t)) (f u + z)).trans_lt
      (max_lt (hi t) (by rw [e,dist_comm]; exact hi u))
    rw [dist_add_right, h t u hu] at lt
    exact lt_irrefl _ lt
  have inj : Function.Injective i := by
    intro t u e
    rcases lt_trichotomy t u with l|l|l
    · exact (ne t u l e).elim
    · exact l
    · exact (ne u t l e.symm).elim
  exact small.not_ge (mk_real ▸ mk_le_of_injective inj)


private lemma stretch [Nonempty I] (small : #I < 𝔠) (a b : I → FieldOver K)
    (e : ∀ i j, dist (b i) (b j) = dist (a i) (a j)) (x : FieldOver K) :
    ∃ y, ∀ i, dist y (b i) = dist x (a i) := by
  let D i := dist x (a i)
  let r := sInf (Set.range D)
  have hr : IsGLB (Set.range D) r :=
    isGLB_csInf (Set.range_nonempty _) ⟨0, Set.forall_mem_range.mpr (fun _ => dist_nonneg)⟩
  obtain ⟨u,hu,hru,ht,hm⟩ := hr.exists_seq_antitone_tendsto (Set.range_nonempty _)
  choose i hi using hm
  change ∀ n, dist x (a (i n)) = u n at hi
  obtain ⟨z,hz⟩ := ball (fun n => b (i n)) u (fun k => ⟨b (i k), fun n hn => by
    rw [e]
    refine (IsUltrametricDist.dist_triangle_max _ x _).trans ?_
    rw [dist_comm _ x, hi, hi]
    exact max_le (hu hn) le_rfl⟩)
  obtain ⟨y,hy,hy'⟩ := avoid density small b z r
    (hr.2 (Set.forall_mem_range.mpr fun _ => dist_nonneg))
  have hyu n : dist y (b (i n)) ≤ u n :=
    (IsUltrametricDist.dist_triangle_max ..).trans (max_le (hy.trans (hru n)) (hz n))
  refine ⟨y,fun j => le_antisymm ?_ ?_⟩

  · have lo : r ≤ dist x (a j) := hr.1 (Set.mem_range_self j)
    refine le_trans ?_ (max_le lo le_rfl)
    refine ge_of_tendsto' (ht.max tendsto_const_nhds) (fun n => ?_)
    refine (IsUltrametricDist.dist_triangle_max _ (b (i n)) _).trans
      (max_le ((hyu n).trans (le_max_left ..)) ?_)
    rw [e, ← hi]
    rw [dist_comm x (a (i n))]
    exact IsUltrametricDist.dist_triangle_max ..
  · refine le_trans ?_ (max_le (hy' j) le_rfl)
    refine ge_of_tendsto' (ht.max tendsto_const_nhds) (fun n => ?_)
    refine (IsUltrametricDist.dist_triangle_max _ (a (i n)) _).trans ?_
    rw [hi, ← e]
    exact max_le (le_max_left ..) ((IsUltrametricDist.dist_triangle_max ..).trans
      (max_le_max ((dist_comm _ y).trans_le (hyu n)) le_rfl))

theorem rich [CharZero K] [CharZero (FieldOver K)] (sizeK : #K ≤ 𝔠)
    (nt : ∃ q : ℚ, 1 < ‖(q : K)‖) : Rich (FieldOver K) where
  size := by
    refine (mk_le_of_surjective surj).trans ((mk_set_le (raw K : Set (ℕ → K))).trans ?_)
    rw [mk_arrow, lift_id, lift_id, mk_nat]
    exact (power_le_power_right sizeK).trans_eq continuum_power_aleph0
  nontriv := by
    obtain ⟨q,h⟩ := nt
    exact ⟨q, by rw [← map_ratCast (algebraMap K (FieldOver K)), norm_algebraMap,
      norm_one, mul_one]; exact h⟩
  values r hr := by
    obtain ⟨f,h,-⟩ := many density r hr
    exact ⟨_, h 0⟩
  extend := stretch density

end OAI.ArithmeticGeometry.Langlands.FF.Extend.Ultra
