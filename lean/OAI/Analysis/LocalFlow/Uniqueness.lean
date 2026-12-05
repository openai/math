module

public import OAI.Analysis.LocalFlow.IntegralEquation
public import Mathlib.Analysis.ODE.ExistUnique

/-! Uniqueness and time rescaling for solutions of the integral equation. -/

@[expose] public section

open Set Filter Function Metric
open scoped Topology ContDiff unitInterval

noncomputable section

namespace OAI.Analysis.LocalFlow

universe u

variable {E K : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]

section

variable {v : ℝ × E → E} {f g : ℝ → E}

omit [CompleteSpace E] in
theorem eventuallyEq_of_initial_value (h : ContDiff ℝ ∞ v) {x}
    (e : ∀ᶠ t in 𝓝 x, HasDerivAt f (v (t, f t)) t)
    (d : ∀ᶠ t in 𝓝 x, HasDerivAt g (v (t, g t)) t)
    (hfg : f x = g x) : f =ᶠ[𝓝 x] g := by
  obtain ⟨K, P, u, L⟩ :=
    (h.contDiffAt.of_le (m := 1) (by simp)).exists_lipschitzOnWith (x := (x, f x))
  let M (t : ℝ) := Prod.mk t ⁻¹' P
  have a : ∀ t : ℝ, LipschitzOnWith K (curry v t) (M t) := by
    intro t y hy z hz
    specialize L (show (t, y) ∈ P from hy) (show (t, z) ∈ P from hz)
    simpa [Prod.edist_eq] using L
  have b := e.self_of_nhds.continuousAt
  have c := d.self_of_nhds.continuousAt
  exact ODE_solution_unique_of_eventually (.of_forall a)
    (e.and ((continuousAt_id.prodMk b : ContinuousAt (fun t => (t, f t)) x) u))
    (d.and ((continuousAt_id.prodMk c : ContinuousAt (fun t => (t, g t)) x)
      (show P ∈ 𝓝 (x, g x) from hfg ▸ u))) hfg

omit [CompleteSpace E] in
theorem eqOn_of_initial_value (h : ContDiff ℝ ∞ v) {U : Set ℝ}
    (hu : IsOpen U) (Cu : IsPreconnected U)
    (e : ∀ t ∈ U, HasDerivAt f (v (t, f t)) t)
    (d : ∀ t ∈ U, HasDerivAt g (v (t, g t)) t)
    {x : ℝ} (hx : x ∈ U) (hfg : f x = g x) : EqOn f g U := by
  let A := {x ∈ U | f x = g x}
  have u : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    exact inter_mem (hu.mem_nhds hx.1)
      (eventuallyEq_of_initial_value h ((hu.eventually_mem hx.1).mono (fun t z => e t z))
        ((hu.eventually_mem hx.1).mono (fun t z => d t z)) hx.2)
  suffices H : closure A ∩ U ⊆ A from
    fun _ m => (show _ ∈ A from Cu.subset_of_closure_inter_subset u ⟨x, hx, hx, hfg⟩ H m).2
  rintro x ⟨m, n⟩
  refine ⟨n, ?_⟩
  by_contra C
  obtain ⟨y, hy, N⟩ := mem_closure_iff_nhds.mp m _ (((e x n).continuousAt.ne_iff_eventually_ne
    (d x n).continuousAt).mp C)
  exact (hy : f y ≠ g y) N.2

end

namespace IntegralEquation

variable {W : InitialData E K → E} {H : ContDiff ℝ ∞ W} {x : InitialData E K} {t s : ℝ}

variable {p : Curve E}

omit [CompleteSpace K] in
theorem integral_eq (m : residual W H ((x, t), p) = 0) {u : ℝ} (hu : u ∈ timeInterval) :
    extendCurve p u =
      x.2.2 + t • primitive (postcompose H.continuous (rescaledGraph (x, t) p)) u := by
  have c := congrArg (fun p : Curve E => p (⟨u, hu⟩ : timeInterval)) m
  change p ⟨u, hu⟩ - x.2.2 - t • primitive _ _ = 0 at c
  have j := extendCurve_apply (⟨u, hu⟩ : timeInterval) p
  rw [show extendCurve p u = _ from j, sub_eq_iff_eq_add.mp (sub_eq_zero.mp c), add_comm (t • _)]

omit [CompleteSpace K] in
theorem hasDerivAt_scaled (m : residual W H ((x, t), p) = 0) {u : ℝ} (hu : u ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt (extendCurve p) (t • W (x.1, x.2.1 + t * u, extendCurve p u)) u := by
  let L := postcompose H.continuous (rescaledGraph (x, t) p)
  have v : extendCurve L u = W (x.1, x.2.1 + t * u, extendCurve p u) := by
    have v : clampTime u = ⟨u, Ioo_subset_Icc_self hu⟩ :=
      Set.projIcc_of_mem (by norm_num) (Ioo_subset_Icc_self hu)
    change W _ = W _
    exact congrArg W (by simp [rescaledGraph, extendCurve, v]; exact ⟨rfl, rfl⟩)
  rw [← v]
  refine (((hasDerivAt_primitive L u).const_smul t).const_add x.2.2).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv using integral_eq m (Ioo_subset_Icc_self hv)

omit [CompleteSpace K] in
theorem initial_value (m : residual W H ((x, t), p) = 0) : extendCurve p 0 = x.2.2 := by
  simp [integral_eq m (show (0 : ℝ) ∈ timeInterval by simp [timeInterval])]

variable {q : Curve E}

omit [CompleteSpace K] in
theorem rescale (a : residual W H ((x, t), p) = 0) (b : residual W H ((x, s), q) = 0)
    (u : ℝ) (v : |u| ≤ 1) (w : s = u * t) {r : ℝ} (k : r ∈ Ioo (-2 : ℝ) 2) :
    extendCurve q r = extendCurve p (u * r) := by
  refine eqOn_of_initial_value
    (show ContDiff ℝ ∞ (fun z : ℝ × E => s • W (x.1, x.2.1 + s * z.1, z.2)) from
      contDiff_const.smul (H.comp (f := fun z : ℝ × E => (x.1, x.2.1 + s * z.1, z.2)) (by fun_prop)))
    isOpen_Ioo isPreconnected_Ioo
    (fun r k => hasDerivAt_scaled b k) (g := fun r => extendCurve p (u * r)) ?_
    (show (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num) ?_ k
  · intro r k
    have c : u * r ∈ Ioo (-2 : ℝ) 2 := by
      apply abs_lt.mp
      rw [abs_mul]
      nlinarith [abs_nonneg u, abs_nonneg r, abs_lt.mpr k]
    have d : HasDerivAt (fun x : ℝ => u * x) u r := by simpa using (hasDerivAt_id' r).const_mul u
    have z := (hasDerivAt_scaled a c).scomp r d
    rw [smul_smul] at z
    dsimp
    rw [w]
    rw [show t * (u * r) = u * t * r by ring] at z
    exact z
  · simp [initial_value b, initial_value a]

end IntegralEquation

end OAI.Analysis.LocalFlow
