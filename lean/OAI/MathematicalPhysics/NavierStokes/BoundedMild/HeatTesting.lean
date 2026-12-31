module

public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Velocity

/-!
# Heat tests on L∞ paths

Testing at all positive diffusion times separates L∞ states. This lets
us derive the mild equation from a differentiable path, testing by a
backward heat flow whose diffusion time stays strictly positive even at
the final endpoint.
-/

open OAI.Analysis Calculus.JetBounds HeatKernel
open NormEstimates VectorCalculus

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.BoundedMild

open Set _root_.MeasureTheory Filter
open scoped ContDiff Topology FastNormed FastVector FastLp

open scoped RealInnerProductSpace
open KernelOperators

local notation "X" => Leb ⊤ R3
local notation "H" => heatLp (d := 3) (E := R3) (𝕜 := ℝ) ⊤ ⊤

lemma eq_zero_of_test {f : X}
    (test : ∀ g : Leb 1 R3, ∫ x, ⟪f x, g x⟫ = 0) : f = 0 := by
  have hi (s : Set R3) (_ : MeasurableSet s) (fin : volume s < ⊤) : IntegrableOn f s := by
    have : IsFiniteMeasure (volume.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact ((Lp.memLp f).restrict s).integrable le_top
  apply Lp.ext
  refine EventuallyEq.trans (ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite hi fun s hs fin => ?_)
    (Lp.coeFn_zero ..).symm
  let y := ∫ x in s, f x
  have mem : MemLp (s.indicator (fun _ => y)) 1 volume :=
    memLp_indicator_const _ hs y (Or.inr fin.ne)
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  change innerSL ℝ y (∫ x in s, f x) = 0
  rw [← (innerSL ℝ y).integral_comp_comm (hi s hs fin), ← integral_indicator hs,
    ← test (mem.toLp _)]
  apply integral_congr_ae
  filter_upwards [mem.coeFn_toLp] with x hx
  by_cases h : x ∈ s <;> simp [hx, h, real_inner_comm]

theorem eq_of_heatLp {f g : X} (test : ∀ t : ℝ, 0 < t → H t f = H t g) : f = g := by
  apply sub_eq_zero.mp
  apply eq_zero_of_test
  intro a
  have h := trace_pair (tendsto_id.mono_left nhdsWithin_le_nhds)
    (l := 𝓝[>] (0 : ℝ)) eventually_mem_nhdsWithin (f := f - g)
    (u := fun _ => (0 : X)) (by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [test t ht]) a
  have zero : (∫ x, ⟪(0 : X) x, a x⟫) = 0 := by simp
  exact (tendsto_nhds_unique h tendsto_const_nhds).trans zero

variable {v : R3 → R3} {t : ℝ}

lemma heatLp_rep {f : X} (rep : f =ᵐ[volume] v) (ht : 0 < RCLike.re t) :
    H t f =ᵐ[volume] heat t v := by
  rw [← heat_congr ht rep]
  exact heatLp_ae le_rfl ht _

lemma deriv_heatLp (bc : BoundedContDiff 2 v) (ht : 0 < RCLike.re t)
    {f : X} (rep : f =ᵐ[volume] v) :
    HasDerivAt (fun s => H s f) (H t (asLp ⊤ (coordLaplacian v))) t := by
  have h := evolutionOperator_heat.deriv_lp ht le_top (bc_memLp bc) le_rfl
  rw [evolutionOperator_heat.coordLaplacian_comm ht bc] at h
  refine (h.congr_deriv (Lp.ext ?_)).congr_of_eventuallyEq ?_
  · have eq := heatLp_rep (asLp_ae (memLp_coordLaplacian bc)) ht
    exact (asLp_ae ((Lp.memLp _).ae_eq eq)).trans eq.symm
  filter_upwards [eventually_re_pos ht] with s hs
  have eq := heatLp_rep rep hs
  exact Lp.ext (eq.trans (asLp_ae ((Lp.memLp _).ae_eq eq)).symm)

lemma deriv_backward_heat {ν s z : ℝ} (hz : 0 < RCLike.re (z + ν * (t - s)))
    {u : ℝ → X} {rhs : X} (du : HasDerivAt u rhs s)
    (bc : BoundedContDiff 2 v) (rep : u s =ᵐ[volume] v) :
    HasDerivAt (fun r => H (z + ν * (t - r)) (u r))
      (H (z + ν * (t - s)) (rhs - ν • asLp ⊤ (coordLaplacian v))) s := by
  have clock := (((hasDerivAt_id' s).const_sub t).const_mul ν).const_add z
  have op := ((differentiableAt_heatLp (d := 3) (E := R3) (p := ⊤) le_rfl hz).hasDerivAt).scomp s clock
  have frozen := (deriv_heatLp bc hz rep).scomp s clock
  have eq := (op.clm_apply (hasDerivAt_const s (u s))).unique frozen
  rw [map_zero, add_zero] at eq
  refine (op.clm_apply du).congr_deriv ?_
  rw [eq, map_sub, map_smul, mul_neg_one, neg_smul, ← sub_eq_neg_add, Function.comp_apply]

/-- Positive-diffusion tests also differentiate the mild identity. -/
theorem Solves.deriv_tested {ν T z : ℝ} {f : X} {u : ℝ → X}
    (h : Solves ν f T u) (hν : 0 < ν) (hz : 0 < z) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => H (z + ν * (t - s)) (u s))
      (-(stokesLp ⊤ ⊤ z (flux t (u t)))) t := by
  let lag s := z + ν * (t - s)
  let g s := -(stokesLp ⊤ ⊤ (lag s) (flux s (u s)))
  let I := Ioo 0 T ∩ lag ⁻¹' Ioi 0
  have c : Continuous lag := by fun_prop
  have op : IsOpen I := isOpen_Ioo.inter (isOpen_Ioi.preimage c)
  have mem : t ∈ I := ⟨ht, by simp [lag, hz]⟩
  have cont : ContinuousOn g I := by
    have stress : Continuous (fun x => flux 0 x) := by unfold flux; fun_prop
    have v : ContinuousOn u I := h.cont.mono fun _ hs => Ioo_subset_Ioc_self hs.1
    have visc : ContinuousOn (fun s => stokesLp ⊤ ⊤ (lag s)) I := fun s hs =>
      ((differentiableAt_stokesLp le_rfl (z := lag s) hs.2).continuousAt.comp
        c.continuousAt).continuousWithinAt
    exact (visc.clm_apply (stress.comp_continuousOn v)).neg
  have balance (s : ℝ) (hs : s ∈ I) : IntervalIntegrable g volume 0 s ∧
      H (lag s) (u s) = H (lag 0) f + ∫ r in (0 : ℝ)..s, g r := by
    have hp : 0 < RCLike.re (lag s) := hs.2
    have here := Ioo_subset_Icc_self hs.1
    have form := (solves_iff hν).mp h
    have integ := form.integrable here
    have eq : EqOn (fun r => H (lag s) (kernel ν s r (flux r (u r)))) g (Ioo 0 s) := by
      intro r hr
      dsimp only [g]
      rw [kernel, neg_apply, map_neg,
        heatLp_stokesLp le_rfl le_rfl hp (w := ν * (s - r)) (mul_pos hν (sub_pos.mpr hr.2)),
        show lag s + ν * (s - r) = lag r by unfold lag; ring]
    refine ⟨?_, ?_⟩
    · have i : IntervalIntegrable (fun r => H (lag s) (kernel ν s r (flux r (u r)))) volume 0 s :=
        ⟨(H (lag s)).integrable_comp integ.1, (H (lag s)).integrable_comp integ.2⟩
      exact i.congr_uIoo (by rwa [uIoo_of_le here.1])
    rw [form.eqn here, map_add, ← (H (lag s)).intervalIntegral_comp_comm integ,
      Volterra.integral_congr_Ioo here.1 eq, free,
      heatLp_heatLp le_rfl le_rfl hp (w := ν * s) (mul_pos hν hs.1.1),
      show lag s + ν * s = lag 0 by unfold lag; ring]
  have d := (intervalIntegral.integral_hasDerivAt_right (balance t mem).1
    (cont.stronglyMeasurableAtFilter op _ mem) (cont.continuousAt (op.mem_nhds mem))).const_add
      (H (lag 0) f)
  exact (d.congr_of_eventuallyEq ((op.eventually_mem mem).mono fun _ hs =>
    (balance _ hs).2)).congr_deriv (by simp [g, lag])

/-- Equation at a smooth spatial slice of a differentiable mild path. -/
theorem Solves.projected {ν T z : ℝ} {f : X} {u : ℝ → X} {rhs : X}
    (h : Solves ν f T u) (hν : 0 < ν) (hz : 0 < z) (ht : t ∈ Ioo 0 T)
    (du : HasDerivAt u rhs t) (bc : BoundedContDiff 2 v) (rep : u t =ᵐ[volume] v) :
    H z (rhs - ν • asLp ⊤ (coordLaplacian v)) = -(stokesLp ⊤ ⊤ z (flux t (u t))) := by
  have d := deriv_backward_heat (z := z) (ν := ν) (t := t) (by simpa) du bc rep
  simpa only [sub_self, mul_zero, add_zero] using d.unique (h.deriv_tested hν hz ht)

end OAI.MathematicalPhysics.NavierStokes.BoundedMild
