module

public import OAI.AlgebraicGeometry.Langlands.Betti.Finite
public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Tame

/-!
Cutoffs for cusp metric. All smooth forms on compact X are bounded upstairs.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Set Filter Topology
namespace CuspData
open Cusp Form

variable {U X : Type} [TopologicalSpace U] [PlotSpace U]
  [TopologicalSpace X] [PlotSpace X]
  {n : ℕ} {f : U → X} {ι : Type} {g : ι → U → ℂ} (h : CuspData n f g)

include h in
lemma nice [Nice X] : Nice U := by
  have he := (isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨h.iso.holo.continuous, h.injective, h.iso.isOpenMap⟩).isEmbedding
  have := he.t2Space
  have := he.secondCountableTopology
  exact h.iso.nice

variable [Fintype ι]

private lemma radius_bound {x M r : ℝ} (hm : 0 ≤ M) (hr : 0 ≤ r)
    (h : x^2 ≤ M * r^2) : x ≤ √M * r := by
  simpa [Real.sqrt_mul hm, Real.sqrt_sq hr] using Real.le_sqrt_of_sq_le h

lemma cutoffs [Nice U] : Nonempty (Cutoffs n h.metric) := by
  let F u := ∑ i, height (g i u)
  have hF : PSmooth F :=
    PSmooth.sum fun i _ u => ((h.holo i).psmooth u).post (height_cd (h.ne i u))
  refine cutoffs_of_height hF ?_ (∑ _i : ι, √(4 * n)) (by positivity) ?_
  · intro c
    obtain ⟨M,hm,hM⟩ := height_proper c
    apply (h.proper.isCompact_preimage (isCompact_closedBall 0 M)).of_isClosed_subset
      (isClosed_le hF.continuous continuous_const)
    intro u hu
    have hi i : height (g i u) ≤ c :=
      (Finset.single_le_sum (f := fun i => height (g i u)) (fun _ _ => height_nonneg _)
        (Finset.mem_univ i)).trans hu
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨(pi_norm_le_iff_of_nonneg hm).mpr fun i => (hM _ (h.ne _ _) (hi i)).1,
      (pi_norm_le_iff_of_nonneg hm).mpr fun i => (hM _ (h.ne _ _) (hi i)).2⟩
  · intro e z he
    let L i := (fderiv ℝ height (g i (e z))).comp
      ((fderiv ℂ (g i ∘ e) z).restrictScalars ℝ)
    have hd i : HasFDerivAt (height ∘ g i ∘ e) (L i) z :=
      ((height_cd (h.ne i (e z))).differentiableAt (by simp)).hasFDerivAt.comp
        (f := g i ∘ e) z
        ((((h.holo i).plot he.plot).analyticAtC.differentiableAt.hasFDerivAt).restrictScalars ℝ)
    have hd' : HasFDerivAt (F ∘ e) (∑ i, L i) z := HasFDerivAt.fun_sum fun i _ => hd i
    rw [hd'.fderiv]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (L i).opNorm_le_bound (by positivity) fun v =>
      radius_bound (by positivity) (norm_nonneg _) ?_
    rw [mul_assoc]
    exact (height_diff (h.ne i (e z)) (fderiv ℂ (g i ∘ e) z v)).trans
      (mul_le_mul_of_nonneg_left (h.derivative_le he i v) (by norm_num))

lemma tame [Nice U] [PureDim U n] [MeasurableSpace U] [BorelSpace U] :
    Tame n h.metric := ⟨h.kaehler,h.volume_finite,h.cutoffs⟩

lemma coordinate_bound (b : Patch X n) (e : Patch U n) (z) (he : Normal h.metric e z)
    (hx : f (e z) ∈ b.target) (k : Fin n → ι)
    (hk : ∀ᶠ y in 𝓝 (f (e z)), ∀ u, f u = y → ∀ j, b.symm y j = g (k j) u)
    {M} (hm : 0 ≤ M) (hM : ∀ j, scale (b.symm (f (e z)) j) ≤ M) :
    ‖fderiv ℂ (b.symm ∘ f ∘ e) z‖ ≤ √(M * n) := by
  have hp := h.iso.holo.plot he.plot
  have hp' := (b.holoAt_symm hx).plot (p := f ∘ e) hp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have heq : (fun w => (b.symm ∘ f ∘ e) w j) =ᶠ[𝓝 z] g (k j) ∘ e := by
    filter_upwards [hp.continuousAt.eventually hk] with _ hw using hw _ rfl j
  rw [fderiv_coord_congr hp' j heq]
  refine radius_bound (by positivity) (norm_nonneg _) ?_
  have hs := scale_pos (h.ne (k j) (e z))
  have hd := h.derivative_le he (k j) v
  rw [density, inv_mul_le_iff₀ hs] at hd
  have hs' := hM j
  rw [hk.self_of_nhds _ rfl j] at hs'
  rw [mul_assoc]
  exact hd.trans (mul_le_mul_of_nonneg_right hs' (by positivity))

lemma local_bound (a : Form X) (x : X) :
    ∃ C, ∀ᶠ y in 𝓝 x, ∀ (e : Patch U n) z, Normal h.metric e z → f (e z) = y →
      ‖(pull h.iso.holo a).ev e z‖ ≤ C := by
  obtain ⟨b,hx,k,hk⟩ := h.patch_coords x
  have hb := (b.holoAt_symm hx).continuousAt
  have ha := (a.cd (b.plot (b.map_target hx))).continuousAt.comp hb
  obtain ⟨D,hD⟩ := exists_gt ‖a.ev b (b.symm x)‖
  let S (y : X) (j : Fin n) := scale (b.symm y j)
  have hc : ContinuousAt S x :=
    continuousAt_pi.mpr fun j => scale_cont.continuousAt.comp
      ((continuous_apply j).continuousAt.comp hb)
  obtain ⟨M,hM⟩ := exists_gt ‖S x‖
  have hc' : Continuous (fun p : (V n →L[ℂ] V n) × Blade n => Blade.cPull p.1 p.2) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (Blade.cdCPull (r := 1) contDiffAt_fst contDiffAt_snd).continuousAt
  have := FiniteDimensional.proper ℂ (V n →L[ℂ] V n)
  have := FiniteDimensional.proper ℂ (Blade n)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall 0 √(M*n)).prod (isCompact_closedBall 0 D))
    |>.exists_bound_of_continuousOn hc'.continuousOn
  refine ⟨C, ?_⟩
  filter_upwards [b.open_target.mem_nhds hx, eventually_eventually_nhds.mpr hk,
    ha.norm.eventually_lt continuousAt_const hD, hc.norm.eventually_lt continuousAt_const hM]
    with y hy hk' hd hm
  rintro e z he rfl
  have hp := h.iso.holo.plot he.plot
  rw [ev_pull _ _ he.plot, a.patch_apply hp (b.map_target hy) (b.right_inv hy).symm]
  refine hC (_,_) ⟨?_,?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact h.coordinate_bound b e z he hy k hk' ((norm_nonneg _).trans hm.le)
      (fun j => (le_abs_self _).trans ((norm_le_pi_norm (S (f (e z))) j).trans hm.le))
  · rw [Metric.mem_closedBall, dist_zero_right]; exact hd.le

lemma bounded_pull [CompactSpace X] (a : Form X) :
    Bounded n h.metric (pull h.iso.holo a) := by
  let P (s : Set X) := ∃ C, ∀ (e : Patch U n) z, Normal h.metric e z → f (e z) ∈ s →
    ‖(pull h.iso.holo a).ev e z‖ ≤ C
  have hall : P univ := by
    refine isCompact_univ.induction_on (p := P)
      ⟨0,fun _ _ _ hx => hx.elim⟩ ?_ ?_ ?_
    · rintro _ _ hs ⟨C,hC⟩
      exact ⟨C, fun _ _ he hx => hC _ _ he (hs hx)⟩
    · rintro _ _ ⟨C,hC⟩ ⟨D,hD⟩
      refine ⟨max C D, fun _ _ he hx => hx.elim
        (fun hy => le_max_of_le_left (hC _ _ he hy))
        (fun hy => le_max_of_le_right (hD _ _ he hy))⟩
    · intro x _
      obtain ⟨C,hC⟩ := h.local_bound a x
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hC, C, fun _ _ he hx => hx _ _ he rfl⟩
  obtain ⟨C,hC⟩ := hall
  exact ⟨max 0 C, le_max_left .., fun _ _ he => le_max_of_le_right (hC _ _ he trivial)⟩

end CuspData
end OAI.AlgebraicGeometry.Langlands.Betti
