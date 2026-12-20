module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A discrete divergence argument

A lower bound supplied only by scaled finite differences of error functions
tending to zero locally uniformly cannot remain positive. We give a version
without measurability, used when tilting pulses.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open Filter
open scoped Topology

variable {X I : Type*} [NormedAddCommGroup X]

lemma discrete (f : Finset I) (x : X) (v : I → X) {L : ℝ} (hv : ∀ i, ‖v i‖ ≤ L)
    {m : ℕ} (hm : 0 < m) (e : I → X → ℝ) (ε c : ℝ)
    (he : ∀ y, dist y x ≤ f.card * (m * L) → ∀ i ∈ f, |e i y| ≤ ε)
    (hd : ∀ y, dist y x ≤ f.card * (m * L) →
      c ≤ ∑ i ∈ f, (e i (y + v i) - e i y)) :
    m * c ≤ f.card * (2 * ε) := by
  classical
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  induction f using Finset.induction_on generalizing e ε c with
  | empty =>
      have hc := hd x (by simp)
      simp at hc ⊢
      exact mul_nonpos_of_nonneg_of_nonpos hm'.le hc
  | @insert i f hi ih =>
      simp only [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        at he hd ⊢
      let E (j) (y) := ∑ k ∈ Finset.range m, e j (y + k • v i)
      have dist_le {y : X} (hy : dist y x ≤ f.card * (m * L)) {k : ℕ} (hk : k ≤ m) :
          dist (y + k • v i) x ≤ f.card * (m * L) + m * L := by
        apply (dist_triangle _ y _).trans
        rw [dist_eq_norm_sub, add_sub_cancel_left, add_comm]
        refine add_le_add hy ((norm_nsmul_le ..).trans ?_)
        exact mul_le_mul (by exact_mod_cast hk) (hv i) (norm_nonneg _) hm'.le
      suffices h : m * (m * c - 2 * ε) ≤ f.card * (2 * (m * ε)) by
        apply le_of_mul_le_mul_left _ hm'
        linear_combination h
      apply ih E
      · intro y hy j hj
        refine (Finset.abs_sum_le_sum_abs ..).trans ?_
        simpa using Finset.sum_le_sum (s := Finset.range m) (fun k hk =>
          he _ (dist_le hy (Finset.mem_range.mp hk).le) j (Finset.mem_insert_of_mem hj))
      · intro y hy
        have di : E i (y + v i) - E i y ≤ 2 * ε := by
          unfold E
          rw [← Finset.sum_sub_distrib]
          simp_rw [add_assoc, ← succ_nsmul']
          rw [Finset.sum_range_sub (fun k => e i (y + k • v i))]
          have up := (abs_le.mp (he _ (dist_le hy le_rfl) i (Finset.mem_insert_self ..))).2
          have lo := (abs_le.mp (he _ (dist_le hy (Nat.zero_le _)) i (Finset.mem_insert_self ..))).1
          linear_combination up + lo
        have all : m * c ≤ ∑ j ∈ insert i f, (E j (y + v j) - E j y) := by
          unfold E
          simp_rw [← Finset.sum_sub_distrib] -- inner
          rw [Finset.sum_comm]
          rw [show (m : ℝ) * c = ∑ _k ∈ Finset.range m, c by simp]
          apply Finset.sum_le_sum
          intro k hk
          simp_rw [add_right_comm y _ (k • v i)]
          exact hd _ (dist_le hy (Finset.mem_range.mp hk).le)
        rw [Finset.sum_insert hi] at all
        linear_combination all + di

public lemma tube {N Y : Type*} [TopologicalSpace Y] {l : Filter N} {p : N → Y → Prop}
    {s : Set Y} (hs : IsCompact s)
    (h : ∀ y ∈ s, ∀ᶠ z in l ×ˢ 𝓝 y, p z.1 z.2) :
    ∀ᶠ n in l, ∀ y ∈ s, p n y := by
  refine hs.induction_on (p := fun s => ∀ᶠ n in l, ∀ y ∈ s, p n y) ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ hst ht => ht.mono fun _ hn y hy => hn y (hst hy)
  · exact fun _ _ hs ht => (hs.and ht).mono fun _ hn y hy => hy.elim (hn.1 y) (hn.2 y)
  · intro y hy
    obtain ⟨a, ha, b, hb, hab⟩ := eventually_prod_iff.mp (h y hy)
    exact ⟨{y | b y}, mem_nhdsWithin_of_mem_nhds hb, ha.mono (fun _ hn _ => hab hn)⟩

variable [NormedSpace ℝ X] [ProperSpace X] [Fintype I]
variable {N : Type*} {l : Filter N} [l.NeBot]

public lemma divergence {s : N → ℝ} (hs : Tendsto s l (𝓝 0)) (hp : ∀ᶠ n in l, 0 < s n)
    {v : I → N → X} {w : I → X} (hv : ∀ i, Tendsto (v i) l (𝓝 (w i)))
    {x : X} {G : N × X → ℝ} {g : ℝ} (hg : Tendsto G (l ×ˢ 𝓝 x) (𝓝 g))
    {e : I → N × X → ℝ} (he : ∀ᶠ y in 𝓝 x, ∀ i, Tendsto (e i) (l ×ˢ 𝓝 y) (𝓝 0))
    (hd : ∀ᶠ z in l ×ˢ 𝓝 x, G z ≤
      ∑ i, ((e i (z.1, z.2 + s z.1 • v i z.1) - e i z) / s z.1)) :
    g ≤ 0 := by
  by_contra! hpos
  obtain ⟨a, ha, hag⟩ := exists_between hpos
  obtain ⟨p, hp', q, hq, hpq⟩ := eventually_prod_iff.mp ((hg.eventually (lt_mem_nhds hag)).and hd)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hq.and he)
  obtain ⟨M, hM⟩ := (Set.finite_range (fun i => ‖w i‖)).bddAbove
  obtain ⟨L, hL⟩ := exists_gt (max 0 M)
  obtain ⟨hl, hM'⟩ := max_lt_iff.mp hL
  have ev : ∀ᶠ n in l, ∀ i, ‖v i n‖ ≤ L := eventually_all.mpr fun i =>
    (hv i).norm.eventually (ge_mem_nhds ((hM (Set.mem_range_self i)).trans_lt hM'))
  let k : ℝ := Fintype.card I
  have hk : 0 ≤ k := Nat.cast_nonneg _
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℝ, 0 < c ∧ k * (2 * c * L) < r := by
    have h : Continuous (fun c => k * (2 * c * L)) := by fun_prop
    have hh : ∀ᶠ c in 𝓝[>] (0:ℝ), k * (2*c*L) < r :=
      (h.tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa))
    exact (Eventually.and (show ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin) hh).exists
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ k * (2 * δ) < c*a := by
    have h : Continuous (fun δ => k * (2 * δ)) := by fun_prop
    have hh : ∀ᶠ δ in 𝓝[>] (0:ℝ), k * (2*δ) < c*a :=
      (h.tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by simpa using mul_pos hc ha))
    exact (Eventually.and (show ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin) hh).exists
  have ee : ∀ᶠ n in l, ∀ y ∈ Metric.closedBall x r, ∀ i, |e i (n,y)| ≤ δ := by
    refine tube (isCompact_closedBall ..) ?_
    intro y hy
    exact eventually_all.mpr fun i =>
      ((hball hy).2 i).abs.eventually (ge_mem_nhds (by simpa))
  obtain ⟨n, hn, hns, hv', he', hp''⟩ :=
    (hp.and ((hs.eventually (gt_mem_nhds hc)).and (ev.and (ee.and hp')))).exists
  let m := ⌈c / s n⌉₊
  have hmc : c ≤ m * s n := (div_le_iff₀ hn).mp (Nat.le_ceil _)
  have hm : 0 < m := Nat.ceil_pos.mpr (div_pos hc hn)
  have hm' : m * s n ≤ 2*c := by
    have := Nat.ceil_lt_add_one (div_pos hc hn).le
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hn] at this
    linear_combination this + hns
  have scale : (Finset.univ (α := I)).card * (m * (s n * L)) ≤ r := by
    rw [Finset.card_univ, ← mul_assoc (m : ℝ)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm' hl.le) hk).trans hc'.le
  have hfin : m * (a * s n) ≤ (Finset.univ (α := I)).card * (2 * δ) := by
    apply discrete _ x (fun i => s n • v i n) (L := s n * L) _ hm (fun i y => e i (n,y))
    · exact fun y hy i _ => he' y (Metric.mem_closedBall.mpr (hy.trans scale)) i
    · intro y hy
      obtain ⟨h1, h2⟩ := hpq hp'' (hball (Metric.mem_closedBall.mpr (hy.trans scale))).1
      simp only [div_eq_mul_inv, ← Finset.sum_mul] at h2
      rw [← div_eq_mul_inv] at h2
      exact (le_div_iff₀ hn).mp (h1.le.trans h2)
    · intro i
      rw [norm_smul, Real.norm_of_nonneg hn.le]
      exact mul_le_mul_of_nonneg_left (hv' i) hn.le
  rw [Finset.card_univ, mul_comm a, ← mul_assoc] at hfin
  exact hδ'.not_ge ((mul_le_mul_of_nonneg_right hmc ha.le).trans hfin)

end OAI.NumberTheory.BSD.RADCOM.Orchard
