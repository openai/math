module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShape
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Choosing a cluster point

An operation `Render.cluster` for choosing a raw value from a sequence by a
limiting procedure. Its only input is the sequence. It doesn't need to know
the coordinate system or a scale. This is helpful for using a single
procedure in different symbolic computations, across scales. Unlike
`Render.limit`, which works with hypotheses at standard indices, it is used
with hypotheses controlling the input tail including nonstandard indices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Render

set_option autoImplicit false

public section
noncomputable section

open Ultra Filter Topology

variable {R : Type} [AddCommGroup R] [Module ℝ R]

private def WeakCluster (u : ℕ → R) (x : R) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ ℓ : R →ₗ[ℝ] ℝ, Tendsto (fun i => ℓ (u (φ i))) atTop (𝓝 (ℓ x))

open Classical in
/-- Choose a subsequential limit, if one exists (weak topology induced by
all real linear functionals). Used in finite dimensions. -/
def cluster (u : ℕ → R) : R :=
  if h : ∃ x, WeakCluster u x then h.choose else 0

section

variable {ι : Type} [Finite ι] (e : R ≃ₗ[ℝ] ι → ℝ) (u : ℕ → R)

theorem tendsto_cluster (N : ℕ) (C : ℝ)
    (h : ∀ n, N ≤ n → ∀ i, |e (u n) i| ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => e (u (φ i))) atTop (𝓝 (e (cluster u))) := by
  have hb : ∀ᶠ n in atTop, e (u n) ∈ Set.Icc (fun _ => -C) (fun _ => C) :=
    (eventually_ge_atTop N).mono fun _ hn =>
      ⟨fun _ => (abs_le.mp (h _ hn _)).1, fun _ => (abs_le.mp (h _ hn _)).2⟩
  have hex : ∃ x, WeakCluster u x := by
    obtain ⟨z, _, φ, hm, ht⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
    refine ⟨e.symm z, φ, hm, fun ℓ => ?_⟩
    let L := ℓ.comp e.symm.toLinearMap
    have := (L.continuous_of_finiteDimensional.tendsto z).comp ht
    simpa only [L, Function.comp_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using this
  rw [cluster, dite_eq_left hex]
  obtain ⟨φ, hm, ht⟩ := hex.choose_spec
  exact ⟨φ, hm, tendsto_pi_nhds.mpr fun i => ht ((LinearMap.proj i).comp e.toLinearMap)⟩

theorem approx_cluster (N : ℕ) (C : ℝ) (h : ∀ n, N ≤ n → ∀ i, |e (u n) i| ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n, N ≤ n ∧ ∀ i, |e (u n) i - e (cluster u) i| ≤ ε := by
  obtain ⟨φ, hm, ht⟩ := tendsto_cluster e u N C h
  have ha : ∀ᶠ j in atTop, ∀ i, |e (u (φ j)) i - e (cluster u) i| ≤ ε := by
    simp only [← Real.dist_eq]
    exact eventually_all.mpr fun i =>
      (Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp ht i) _ hε).mono fun _ => le_of_lt
  obtain ⟨j,hj,hj'⟩ := ((hm.tendsto_atTop.eventually (eventually_ge_atTop N)).and ha).exists
  exact ⟨_,hj,hj'⟩

end

variable [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [RepsCart A R]

theorem exists_pos_flat : ∃ ε : Hy ℝ, Ev (0 < ε) ∧ Flat ε := by
  refine ⟨stepR Zoom.big, .of_forall (stepR_pos _), flat_iff.mpr fun p => ?_⟩
  filter_upwards [Zoom.huge.one_lt, Zoom.huge p (.const _)] with i h hp
  rw [abs_of_pos (stepR_pos _)]
  exact Real.rpow_lt_rpow_of_exponent_lt h (neg_lt_neg hp)

/-- If every member of an internal tail has some reading, then `cluster`
reads as one of those values. -/
theorem cluster_reads_ex {u : Hy (ℕ → R)} (N : Hy ℕ)
    (h : ∀ n : Hy ℕ, Ev (N ≤ n) → ∃ a : A, Reads a (u n)) :
    ∃ n : Hy ℕ, Ev (N ≤ n) ∧ ∃ a : A, Reads a (u n) ∧ Reads a (cluster u) := by
  obtain ⟨ε, hp, hf⟩ := exists_pos_flat
  let e : R ≃ₗ[ℝ] Cart.Index A → ℝ := RepsCart.coord
  have hb : Ev (∀ j, N ≤ j → ∀ i, |e (u j) i| ≤ 1 / ε) := by
    refine ev_forall.mpr fun n => ev_imp.mpr fun hn => eventually_all.mpr fun i => ?_
    obtain ⟨a, ha⟩ := h n hn
    have hm : Moderate (e (u n) i) := (RepsCart.reads_iff.mp ha i).moderate
    filter_upwards [(hf.mul_left hm).lt 0, hp] with _ hj hj'
    rw [abs_mul, abs_of_pos hj', stepR_zero] at hj
    exact (le_div_iff₀ hj').mpr hj.le
  obtain ⟨n, hn⟩ := ev_exists.mp ((hb.and hp).mono fun he => approx_cluster e u N _ he.1 ε he.2)
  obtain ⟨hle, hclose⟩ := ev_and.mp hn
  obtain ⟨a, ha⟩ := h n hle
  refine ⟨n, hle, a, ha, RepsCart.reads_iff.mpr fun i => ?_⟩
  refine (RepsCart.reads_iff.mp ha i).of_flat (hf.of_bound (.of_abs_le ?_))
  exact hclose.mono fun he => (abs_sub_comm ..).trans_le ((he i).trans (le_abs_self _))

/-- If every member of a tail has a specified reading, `cluster` does too. -/
theorem cluster_reads {u : Hy (ℕ → R)} {a : A} (N : Hy ℕ)
    (h : ∀ n : Hy ℕ, Ev (N ≤ n) → Reads a (u n)) :
    Reads a (cluster u) := by
  obtain ⟨n, hn, _, hb, hc⟩ := cluster_reads_ex N fun n hn => ⟨a, h n hn⟩
  exact hb.uniq (h n hn) ▸ hc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Render
