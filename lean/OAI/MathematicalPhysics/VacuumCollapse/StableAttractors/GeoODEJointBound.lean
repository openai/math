module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuity from bounds a derivative higher

A homogeneous principle on a finite dimensional spatial domain:
pointwise continuity in the parameter + locally uniform spatial bounds
through order k+1 (positive orders only) ⇒ `Joint` to order k
(`joint_of_bdd_on`).

Bootstrap proof. A bound on first derivatives gives spatial equicontinuity,
upgrading parameter continuity to joint continuity. With a bound on the
second derivatives, the first derivatives have the same spatial
equicontinuity; approximate them by a finite difference with small fixed
step size, to propagate parameter continuity one order up
(`continuousAt_fderiv_of_bdd`). Iterate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive

public section

set_option autoImplicit false

open Set Function Filter Metric
open scoped Topology

variable {P E F : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : P} {x : E} {f : P → E → F}

-- begin internal

private theorem spatial {C : ℝ}
    (hb : ∀ᶠ z in 𝓝 (p, x), DifferentiableAt ℝ (f z.1) z.2 ∧ ‖fderiv ℝ (f z.1) z.2‖ ≤ C) :
    Tendsto (fun z : P × E => dist (f z.1 x) (f z.1 z.2)) (𝓝 (p, x)) (𝓝 0) := by
  have t : Tendsto (fun z : P × E => (z.1, x, z.2)) (𝓝 (p, x)) (𝓝 (p, x, x)) :=
    continuousAt_fst.prodMk_nhds (tendsto_const_nhds.prodMk_nhds continuousAt_snd)
  have hc : ContinuousAt (fun z : P × E => C * dist x z.2) (p, x) := by fun_prop
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (t.eventually (eventually_dist_image_le hb)) (by simpa using hc.tendsto)

-- end internal

theorem continuousAt_of_fderiv_bdd {C : ℝ}
    (hc : ContinuousAt (fun q => f q x) p)
    (hb : ∀ᶠ z in 𝓝 (p, x), DifferentiableAt ℝ (f z.1) z.2 ∧ ‖fderiv ℝ (f z.1) z.2‖ ≤ C) :
    ContinuousAt (uncurry f) (p, x) := /-impl-/
  (hc.comp_of_eq continuousAt_fst rfl).tendsto.congr_dist (spatial hb)

variable [FiniteDimensional ℝ E]

theorem continuousAt_fderiv_of_bdd {C : ℝ}
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt (fun q => f q y) p)
    (hb : ∀ᶠ z in 𝓝 (p, x), DifferentiableAt ℝ (f z.1) z.2 ∧
      DifferentiableAt ℝ (fderiv ℝ (f z.1)) z.2 ∧ ‖fderiv ℝ (fderiv ℝ (f z.1)) z.2‖ ≤ C) :
    ContinuousAt (fun z : P × E => fderiv ℝ (f z.1) z.2) (p, x) := /-impl-/ by
  let D q := fderiv ℝ (f q)
  have bd := hb.mono fun _ h => h.2
  refine continuousAt_of_fderiv_bdd (f := D) ?_ bd
  -- Finite dimensional domain: check continuity in parameters
  -- on one direction at a time.
  refine continuousAt_clm_apply.mpr fun u => ?_
  refine continuousAt_of_locally_uniform_approx_of_continuousAt fun s hs => ?_
  obtain ⟨ε, hε, hs⟩ := uniformity_basis_dist_le.mem_iff.mp hs
  obtain ⟨δ, hδ, hd⟩ := exists_pos_mul_lt hε ‖u‖
  have h : ∀ᶠ z in 𝓝 (p, x), DifferentiableAt ℝ (f z.1) z.2 ∧ ‖D z.1 z.2 - D z.1 x‖ ≤ δ := by
    filter_upwards [hb, (spatial (f := D) bd).eventually (ge_mem_nhds hδ)] with z hz he
    exact ⟨hz.1, by rw [← dist_eq_norm, dist_comm]; exact he⟩
  obtain ⟨V, hV, U, hU, h⟩ := mem_nhds_prod_iff.mp (eventually_norm_image_sub_le (D · x) h)
  -- Pick small step size t in direction u.
  have ty : Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 x) := by
    simpa using (show ContinuousAt (fun t : ℝ => x + t • u) 0 by fun_prop).tendsto
  obtain ⟨t, ht, htu, hy⟩ :=
    (((ty.prodMk_nhds tendsto_const_nhds).eventually hU).and (ty.eventually hc)).exists_gt
  refine ⟨V, hV, fun q => t⁻¹ • (f q (x + t • u) - f q x),
    continuousAt_const.smul (hy.sub hc.self_of_nhds), fun q hq => ?_⟩
  apply hs
  change dist (D q x u) _ ≤ ε
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr ht.ne')
  rw [dist_comm, dist_eq_norm, ← norm_smul, smul_sub, smul_inv_smul₀ ht.ne', ← map_smul]
  have err := h (a := (q, x + t • u, x)) ⟨hq, htu⟩
  simp only [mem_ofPred] at err
  rw [add_sub_cancel_left, norm_smul, mul_comm δ, mul_assoc] at err
  exact err.trans (mul_le_mul_of_nonneg_left hd.le (norm_nonneg t))

variable {k : ℕ∞}

/-- On an open region. The bound can depend on the point, but must be
locally uniform in parameters and argument. -/
theorem joint_of_bdd_on {U : Set (P × E)} (hU : IsOpen U)
    (hc : ∀ z ∈ U, ContinuousAt (fun q => f q z.2) z.1)
    (hf : ∀ z ∈ U, ContDiffAt ℝ (k + 1 : ℕ∞) (f z.1) z.2)
    (hb : ∀ z ∈ U, ∀ n : ℕ, n ≤ k →
      ∃ C, ∀ᶠ w in 𝓝 z, ‖iteratedFDeriv ℝ (n + 1) (f w.1) w.2‖ ≤ C)
    (hx : (p, x) ∈ U) :
    Joint k f p x := /-impl-/ by
  intro n hn
  have lt {n : ℕ} (h : n ≤ k) : (n : WithTop ℕ∞) < (↑(k + 1 : ℕ∞)) :=
    WithTop.coe_lt_coe.mpr <| lt_of_lt_of_le (Nat.cast_lt.mpr n.lt_succ_self)
      (by rw [Nat.cast_succ]; gcongr)
  refine (eventually_mem_set.mpr (hU.mem_nhds hx)).mono (fun z hz =>
    ⟨(hf z hz).of_le (lt hn).le, ?_⟩)
  induction n generalizing z with
  | zero =>
    obtain ⟨C, b⟩ := hb z hz 0 hn
    have h : ContinuousAt (uncurry f) (z.1, z.2) := by
      apply continuousAt_of_fderiv_bdd (C := C) (hc z hz)
      filter_upwards [hU.mem_nhds hz, b] with w hw bw
      exact ⟨(hf w hw).differentiableAt (by simp), (norm_iteratedFDeriv_one _).symm.le.trans bw⟩
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.continuousAt.comp h
  | succ n ih =>
    obtain ⟨C, b⟩ := hb z hz (n + 1) hn
    have hn' : (n : ℕ∞) ≤ k := (Nat.cast_le.mpr n.le_succ).trans hn
    have hd : ContinuousAt (fun w : P × E =>
        fderiv ℝ (iteratedFDeriv ℝ n (f w.1)) w.2) (z.1, z.2) := by
      refine continuousAt_fderiv_of_bdd (f := fun q => iteratedFDeriv ℝ n (f q)) (C := C) ?_ ?_
      · have : Tendsto (fun y => (z.1, y)) (𝓝 z.2) (𝓝 z) :=
          tendsto_const_nhds.prodMk_nhds tendsto_id
        filter_upwards [this.eventually (hU.mem_nhds hz)] with y hy
        exact (ih hn' _ hy).comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
      · filter_upwards [hU.mem_nhds hz, b] with w hw bw
        refine ⟨(hf w hw).differentiableAt_iteratedFDeriv (lt hn'), ?_, ?_⟩
        · rw [fderiv_iteratedFDeriv]
          exact (LinearIsometryEquiv.differentiableAt _).comp _
            ((hf w hw).differentiableAt_iteratedFDeriv (lt hn))
        · rw [fderiv_iteratedFDeriv, ← norm_iteratedFDeriv_one,
            LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_one,
            norm_fderiv_iteratedFDeriv]
          exact bw
    simp_rw [iteratedFDeriv_succ_eq_comp_left]
    exact (continuousMultilinearCurryLeftEquiv ℝ _ F).symm.continuous.continuousAt.comp hd

theorem Joint.of_locally_bounded (hc : Continuous f) (U : Set E) (hU : IsOpen U)
    (hf : ∀ p x, x ∈ U → ContDiffAt ℝ (k + 1 : ℕ∞) (f p) x)
    (hb : ∀ j : ℕ, j ≤ k + 1 → ∀ x ∈ U, ∃ C, ∀ᶠ y in 𝓝 x, ∀ p, ‖iteratedFDeriv ℝ j (f p) y‖ ≤ C)
    (x : E) (hx : x ∈ U) (p : P) :
    Joint k f p x := /-impl-/ by
  refine joint_of_bdd_on (hU.preimage continuous_snd)
    (fun z _ => (continuous_pi_iff.mp hc _).continuousAt) (fun _ => hf _ _) ?_ hx
  intro z hz n hn
  obtain ⟨C, h⟩ := hb (n + 1) (by rw [Nat.cast_succ]; gcongr) _ hz
  exact ⟨C, (continuousAt_snd.eventually h).mono fun w hw => hw w.1⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
