module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeAffine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Regularity from mixed difference bounds

`AxBound` through order n implies continuous differentiability to orders < n,
with sharp bounds on derivatives. The criterion works up to the boundary of convex sets
with nonempty interior.
See `AxBound.contDiffOn`, `AxBound.deriv_le`. If already smooth, the bounds apply
through order n (`AxBound.deriv_le_of_contDiffOn`). At the end of this file
we also prove the sharp converse on convex domains (`axBound_iff_of_contDiffOn`).

Idea:

* First and second order affine differences imply differentiability on the interior.
  Construct the derivative via dyadic rescaling.
* Whenever differentiable, the derivative inherits affine difference bounds with order
  reduced by 1. Add a tiny axis and pass to the limit.
* In particular the derivative extends continuously up to the boundary.
* Iterate, tracking the inherited bounds.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped FastInstances FastInstances.Normed

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Differentiability via dyadic rescaling -/

namespace Dyadic

private def d (n : ℕ) := ((1:ℝ)/2)^n

private theorem d_pos (n : ℕ) : 0 < d n := pow_pos one_half_pos _

private theorem d_tendsto : Tendsto d atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one

private theorem small {r : ℝ} (hr : 0 < r) (v : E) :
    ∀ᶠ n in atTop, ‖d n • v‖ < r := by
  have h := (d_tendsto.smul_const v).norm
  rw [zero_smul, norm_zero] at h
  exact h.eventually (gt_mem_nhds hr)

private def q (f : E → F) (x v : E) (n : ℕ) := (d n)⁻¹ • (f (x + d n • v) - f x)

variable {r K L : ℝ} {f : E → F} {x : E}
  (h₂ : ∀ v w : E, ‖v‖ < r → ‖w‖ < r →
    ‖(f (x + (v+w)) - f x) - ((f (x+v) - f x) + (f (x+w) - f x))‖ ≤ K * ‖v‖ * ‖w‖)
include h₂

private theorem defect (v w : E) (n : ℕ) (hv : ‖d n • v‖ < r) (hw : ‖d n • w‖ < r) :
    ‖q f x (v+w) n - (q f x v n + q f x w n)‖ ≤ (K * ‖v‖ * ‖w‖) * d n := by
  have hp := d_pos n
  simp only [q, smul_add (d n), ← smul_add (d n)⁻¹, ← smul_sub (d n)⁻¹]
  rw [norm_smul_of_nonneg (inv_pos.mpr hp).le, inv_mul_le_iff₀ hp]
  refine (h₂ _ _ hv hw).trans_eq ?_
  rw [norm_smul_of_nonneg hp.le, norm_smul_of_nonneg hp.le]
  ring

private theorem step (v : E) (n : ℕ) (hv : ‖d (n+1) • v‖ < r) :
    dist (q f x v n) (q f x v (n+1)) ≤ (K / 4 * ‖v‖ * ‖v‖) * d n := by
  have ds : d (n+1) = d n / 2 := by unfold d; rw [pow_succ, mul_one_div]
  have hadd : q f x (v+v) (n+1) = (2:ℝ) • q f x v n := by
    rw [q, q, smul_add, ← add_smul, ds, add_halves, smul_smul]
    rw [inv_div, div_eq_mul_inv]
  have h := defect h₂ v v (n+1) hv hv
  rw [hadd, ← two_smul ℝ, ← smul_sub, norm_smul_of_nonneg zero_le_two, ds] at h
  rw [dist_eq_norm]
  refine ((le_div_iff₀' zero_lt_two).mpr h).trans_eq ?_
  ring

variable [CompleteSpace F]

private theorem converges (hr : 0 < r) (v : E) : ∃ a, Tendsto (q f x v) atTop (𝓝 a) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (small hr v)
  have hc : CauchySeq (fun n => q f x v (n+N)) := by
    apply cauchySeq_of_le_geometric _ (K / 4 * ‖v‖ * ‖v‖ * d N) one_half_lt_one
    intro n
    rw [Nat.add_right_comm n 1 N]
    refine (step h₂ v (n+N) (hN _ (by omega))).trans_eq ?_
    rw [mul_assoc _ (d N), d, d, pow_add, mul_comm _ (((1:ℝ)/2) ^ n)]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨a, (tendsto_add_atTop_iff_nat N).mp ha⟩

/-- First and second affine difference bounds at a point give differentiability there. -/
theorem differentiableAt (hr : 0 < r) (h₁ : ∀ v : E, ‖v‖ < r → ‖f (x+v) - f x‖ ≤ L * ‖v‖) :
    DifferentiableAt ℝ f x := by
  choose g hg using converges h₂ hr
  have hadd (v w : E) : g (v+w) = g v + g w := by
    have hz := d_tendsto.const_mul (K * ‖v‖ * ‖w‖)
    rw [mul_zero] at hz
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine le_of_tendsto_of_tendsto ((hg (v+w)).sub ((hg v).add (hg w))).norm hz ?_
    filter_upwards [small hr v, small hr w] with n hv hw using defect h₂ v w n hv hw
  have hbd (v : E) : ‖g v‖ ≤ L * ‖v‖ := by
    refine le_of_tendsto (hg v).norm ?_
    filter_upwards [small hr v] with n hv
    have hp := d_pos n
    rw [q, norm_smul_of_nonneg (inv_pos.mpr hp).le, inv_mul_le_iff₀ hp]
    simpa only [norm_smul_of_nonneg hp.le, mul_left_comm L] using h₁ _ hv
  let G := AddMonoidHom.mk' g hadd
  refine ⟨G.toRealLinearMap (AddMonoidHomClass.continuous_of_bound G L hbd),
    hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr ?_)⟩
  intro c hc
  have ht : Tendsto (fun v : E => ‖v‖) (𝓝 0) (𝓝 0) := by
    simpa using continuous_norm.tendsto (0:E)
  have ht' := ht.const_mul (K / 2)
  rw [mul_zero] at ht'
  filter_upwards [ht.eventually (gt_mem_nhds hr), ht'.eventually (ge_mem_nhds hc)]
    with v hv hv'
  change ‖f (x+v) - f x - g v‖ ≤ c * ‖v‖
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv' (norm_nonneg v))
  have hstep (n : ℕ) := step h₂ v n (by
    rw [norm_smul_of_nonneg (d_pos _).le]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v)
      (pow_le_one₀ one_half_pos.le one_half_lt_one.le)) hv)
  have h := dist_le_of_le_geometric_of_tendsto _ _ one_half_lt_one hstep (hg v) 0
  rw [dist_eq_norm, q, d, pow_zero, inv_one, one_smul, one_smul] at h
  exact h.trans_eq (by ring)

end Dyadic

open Set

/-! ### Domains and extension to boundary -/

/-- Domains for the affine-cube regularity criterion. -/
def CubeDomain (s : Set E) := IsOpen s ∨ Convex ℝ s ∧ (interior s).Nonempty

variable {s : Set E} {f : E → F}

theorem CubeDomain.uniqueDiffOn (hs : CubeDomain s) : UniqueDiffOn ℝ s :=
  hs.elim (fun ho => ho.uniqueDiffOn) fun h => uniqueDiffOn_convex h.1 h.2

private theorem extend_uniform {A D : Type*} [MetricSpace A] [MetricSpace D] [CompleteSpace D]
    {f : A → D} {s : Set A} (hf : UniformContinuousOn f s) :
    ∃ g : A → D, EqOn f g s ∧ ContinuousOn g (closure s) := by
  let i := inclusion (subset_closure (s := s))
  have hi : IsUniformInducing i := Isometry.isUniformInducing fun _ _ => rfl
  have hd : DenseRange i := (denseRange_inclusion_iff _).mpr Subset.rfl
  have h : IsDenseInducing i := ⟨hi.isInducing, hd⟩
  let g := h.extend (s.domRestrict f)
  let G := Function.extend Subtype.val g f
  have hG (x) : G x.val = g x := Subtype.val_injective.extend_apply ..
  rw [uniformContinuousOn_iff_restrict] at hf
  refine ⟨G, ?_, continuousOn_iff_continuous_domRestrict.mpr ?_⟩
  · intro x hx
    exact ((hG (i ⟨x,hx⟩)).trans (h.extend_eq hf.continuous _)).symm
  · rw [show (closure s).domRestrict G = g from funext hG]
    exact (uniformContinuous_uniformly_extend hi hd hf).continuous

private theorem extend_deriv [CompleteSpace F] (hs : CubeDomain s)
    (hc : UniformContinuousOn f s)
    (hd : ∀ x ∈ interior s, DifferentiableAt ℝ f x)
    (hd' : UniformContinuousOn (fderiv ℝ f) (interior s)) :
    DifferentiableOn ℝ f s ∧ ContinuousOn (fderivWithin ℝ f s) s := by
  obtain ⟨g, he, hg⟩ := extend_uniform hd'
  have hc' : s ⊆ closure (interior s) := by
    rcases hs with ho | ⟨cv, hi⟩
    · exact ho.interior_eq.symm.subset.trans subset_closure
    · rw [cv.closure_interior_eq_closure_of_nonempty_interior hi]
      exact subset_closure
  have h x (hx : x ∈ s) : HasFDerivWithinAt f (g x) s x := by
    rcases hs with ho | ⟨cv, hi⟩
    · have hi := ho.interior_eq.symm.subset hx
      rw [← he hi]
      exact (hd _ hi).hasFDerivAt.hasFDerivWithinAt
    obtain ⟨u, e, hu⟩ := extend_uniform hc
    have du y (hy : y ∈ interior s) : HasFDerivAt u (g y) y := by
      rw [← he hy]
      exact (hd _ hy).hasFDerivAt.congr_of_eventuallyEq
        (eventually_of_mem (mem_interior_iff_mem_nhds.mp hy) fun _ hz => (e hz).symm)
    suffices HasFDerivWithinAt u (g x) (closure (interior s)) x from
      (this.mono hc').congr e (e hx)
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (du y hy).differentiableAt.differentiableWithinAt) cv.interior isOpen_interior
      (fun y hy => (hu _ (closure_mono interior_subset hy)).mono
        (interior_subset.trans subset_closure)) ?_
    refine Tendsto.congr' ?_ ((hg _ (hc' hx)).mono subset_closure)
    exact eventually_of_mem self_mem_nhdsWithin fun y hy => (du y hy).fderiv.symm
  exact ⟨fun x hx => (h x hx).differentiableWithinAt,
    (hg.mono hc').congr fun x hx => (h x hx).fderivWithin (hs.uniqueDiffOn x hx)⟩

/-! ### Limits on cubes -/

section

variable {m : Finset ℕ} {α : Type*} {l : Filter α}

theorem OnCube.eventually {P : Cu (α → Prop)} (h : OnCube m (∀ᶠ t in l, P t)) :
    ∀ᶠ t in l, OnCube m (P t) := by
  have h' : ∀ᶠ t in l, ∀ a ∈ m.powerset, Ultra.vertex a P t :=
    (eventually_all_finset m.powerset).mpr (fun _ ha => h.vertex (Finset.mem_powerset.mp ha))
  exact h'.mono fun _ ht _ hj => ht _ (Finset.mem_powerset.mpr hj)

variable {G : Type*} [SeminormedAddCommGroup G]
variable {x : Cu (α → G)} {y : Cu G}

theorem tendsto_cdif (h : OnCube m (Tendsto x l (𝓝 y))) :
    Tendsto (fun t => cdif m (x t)) l (𝓝 (cdif m y)) :=
  tendsto_finsetSum _ fun _ ha => (h.vertex (Finset.mem_powerset.mp ha)).const_smul _

theorem Box.tendsto_N (b : Box) (h : b.At (Tendsto x l (𝓝 y))) :
    Tendsto (fun t => b.N (x t)) l (𝓝 (b.N y)) :=
  tendsto_finsetSum _ fun _ ha =>
    (tendsto_cdif (h.subset (Finset.mem_powerset.mp ha))).norm.div_const _

theorem Box.tendsto_osc (b : Box) (h : b.At (Tendsto x l (𝓝 y))) :
    Tendsto (fun t => b.osc (x t)) l (𝓝 (b.osc y)) :=
  tendsto_finsetSum _ fun _ ha =>
    (tendsto_cdif (h.subset (Finset.mem_powerset.mp (Finset.mem_erase.mp ha).2))).norm.div_const _

end

namespace AxBound

variable {r η : ℝ} {M : ℕ → ℝ} {n k : ℕ}

omit [NormedSpace ℝ F] in
theorem norm_sub_le_convex (hf : AxBound n s r η M f) (hr : 0 < r) (hη : 0 < η)
    (hs : Convex ℝ s) (hn : 1 ≤ n) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ M 1 / r * ‖x - y‖ := by
  let δ := r * min η 1
  have hδ : 0 < δ := mul_pos hr (lt_min hη zero_lt_one)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, dist x y ≤ δ * 2 ^ m := by
    obtain ⟨m, h⟩ := pow_unbounded_of_one_lt (dist x y / δ) one_lt_two
    exact ⟨m, (div_le_iff₀' hδ).mp h.le⟩
  rw [← dist_eq_norm, ← dist_eq_norm]
  induction m generalizing x y with
  | zero =>
    rw [pow_zero, mul_one, dist_eq_norm] at hm
    rw [dist_eq_norm, dist_eq_norm]
    exact hf.norm_sub_le hr hη.le hn hx hy hm
  | succ m ih =>
    rw [pow_succ, ← mul_assoc] at hm
    have h := (div_le_iff₀ zero_lt_two).mpr hm
    let z := midpoint ℝ x y
    have hz : z ∈ s := hs.midpoint_mem hx hy
    have e : ‖(2:ℝ)‖⁻¹ * dist x y = dist x y / 2 := by
      rw [Real.norm_of_nonneg zero_le_two, div_eq_inv_mul]
    have e1 : dist x z = dist x y / 2 := (dist_left_midpoint ..).trans e
    have e2 : dist z y = dist x y / 2 := (dist_midpoint_right ..).trans e
    refine (dist_triangle _ (f z) _).trans ((add_le_add (ih hx hz (e1.le.trans h))
      (ih hz hy (e2.le.trans h))).trans_eq ?_)
    rw [← mul_add, e1, e2, add_halves]

omit [NormedSpace ℝ F] [NormedSpace ℝ E] in
theorem nonneg (hf : AxBound n s r η M f) (hr : 0 ≤ r) (hη : 0 < η)
    (hs : s.Nonempty) (hk : k ≤ n) : 0 ≤ M k := by
  obtain ⟨x, hx⟩ := hs
  let b : Box := ⟨Finset.range k, fun _ => min η 1,
    fun _ => lt_min hη zero_lt_one, fun _ => min_le_right ..⟩
  have hd : b.dim = k := Finset.card_range _
  have hm := hf b (hd.le.trans hk)
    (b.mesh_le_iff.mpr ⟨hη.le, fun _ _ => min_le_left ..⟩)
    x (b.aff_const hr x) (fun _ _ => hx)
  rw [hd] at hm
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hm) (b.step_pos _)

/-! ### Transfer to derivative -/

private theorem op_bound {L : E →L[ℝ] F} {c : ℝ} (hr : 0 < r) (h : ∀ v, ‖v‖ ≤ r → ‖L v‖ ≤ c) :
    ‖L‖ ≤ c / r := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (h 0 (by simpa using hr.le))
  refine L.opNorm_le_bound' (div_nonneg hc hr.le) ?_
  intro v hv
  have hv' := (norm_nonneg v).lt_of_ne (Ne.symm hv)
  have hp := (div_pos hr hv').le
  have he := h ((r/‖v‖) • v) (by rw [norm_smul_of_nonneg hp, div_mul_cancel₀ _ hv])
  rw [map_smul, norm_smul_of_nonneg hp, div_mul_eq_mul_div, div_le_iff₀ hv'] at he
  rwa [div_mul_eq_mul_div, le_div_iff₀' hr]

/-- Derivative bound on open set. -/
theorem deriv (hf : AxBound (n+1) s r η M f) (hr : 0 < r) (hη : 0 < η)
    (hs : IsOpen s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    AxBound n s r η (fun k => M (k+1) / r) (fderiv ℝ f) := by
  intro b hn hm x hx hxs
  rw [div_mul_eq_mul_div]
  refine op_bound hr ?_
  intro v hv
  have emap : cdif b.axes (fderiv ℝ f x) v = cdif b.axes (fderiv ℝ f x v) :=
    map_cdif (ContinuousLinearMap.apply ℝ F v) _ _
  rw [emap]
  have h : b.At (Tendsto (fun t : ℝ => t⁻¹ • (f (x+t•v) - f x)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ f x v))) :=
    fun _ hj => ((hd _ (hxs hj)).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  refine le_of_tendsto (tendsto_cdif h).norm ?_
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, b.At (x+t•v ∈ s) := by
    apply OnCube.eventually
    intro j hj
    have t0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have ht := tendsto_const_nhds (x := x) |>.add (t0.smul_const v)
    rw [zero_smul, add_zero] at ht
    exact ht.eventually (hs.mem_nhds (hxs hj))
  filter_upwards [he, Ioc_mem_nhdsGT (lt_min hη zero_lt_one)] with t hxt ht
  have ha : ‖t • v‖ ≤ r*t := by
    rw [norm_smul_of_nonneg ht.1.le, mul_comm r]
    exact mul_le_mul_of_nonneg_left hv ht.1.le
  rw [cdif_const_smul, norm_smul_of_nonneg (inv_pos.mpr ht.1).le, inv_mul_le_iff₀ ht.1,
    ← mul_assoc, mul_comm t]
  exact hf.delta ht.1 ht.2 ha b hn hm x hx fun _ hj => ⟨hxs hj, hxt hj⟩

omit [NormedSpace ℝ F] in
/-- Deform a cube into the interior and pass to the limit. -/
theorem of_interior (hf : AxBound n (interior s) r η M f)
    (hr : 0 ≤ r) (hs : CubeDomain s) (hc : ContinuousOn f s) : AxBound n s r η M f := by
  rcases hs with ho | ⟨cv, z, hz⟩
  · rwa [ho.interior_eq] at hf
  intro b hd hm x hx hxs
  let y : Cu (ℝ → E) := fun t => (1-t) • x + t • z
  have hy {t : ℝ} (ht : t ∈ Ioc 0 1) : b.At (y t ∈ interior s) :=
    fun _ hj => cv.combo_self_interior_mem_interior (hxs hj) hz (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel ..)
  have hI := Ioc_mem_nhdsGT (zero_lt_one' ℝ)
  have h : b.At (Tendsto (fun t => f (y t)) (𝓝[>] 0) (𝓝 (f x))) := by
    intro j hj
    refine (hc _ (hxs hj)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨?_, mem_of_superset hI (fun t ht => show y t ∈ s from
        interior_subset (hy ht hj))⟩)
    have t0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((t0.const_sub 1).smul_const x).add (t0.smul_const z)
  refine le_of_tendsto (tendsto_cdif h).norm ?_
  filter_upwards [hI] with t ht
  refine hf b hd hm (y t) (((hx.smul (1-t)).add_const (t • z)).mono ?_) (hy ht)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  exact mul_le_of_le_one_left hr (sub_le_self _ ht.1.le)

theorem derivWithin (hf : AxBound (n+1) s r η M f) (hr : 0 < r) (hη : 0 < η)
    (hs : CubeDomain s) (hd : DifferentiableOn ℝ f s)
    (hc : ContinuousOn (fderivWithin ℝ f s) s) :
    AxBound n s r η (fun k => M (k+1) / r) (fderivWithin ℝ f s) := by
  have h x (hx : x ∈ interior s) : DifferentiableAt ℝ f x :=
    (hd x (interior_subset hx)).differentiableAt (mem_interior_iff_mem_nhds.mp hx)
  refine of_interior ?_ hr.le hs hc
  exact ((hf.mono interior_subset).deriv hr hη isOpen_interior h).congr fun _ hx =>
    (fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)).symm

/-! ### First-order regularity -/

theorem differentiableAt [CompleteSpace F] (hf : AxBound 2 s r η M f)
    (hr : 0 < r) (hη : 0 < η) {x : E} (hx : x ∈ interior s) :
    DifferentiableAt ℝ f x := by
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hx' := interior_subset hx
  let δ := min (ε/2) (r * min η 1)
  have hδ : 0 < δ := lt_min (half_pos hε) (mul_pos hr (lt_min hη zero_lt_one))
  have hin {v : E} (h : ‖v‖ < ε) : x + v ∈ s := hs (by
    rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left])
  have hin' {v : E} (h : ‖v‖ < δ) : x + v ∈ s :=
    hin ((lt_min_iff.mp h).1.trans (half_lt_self hε))
  refine Dyadic.differentiableAt (K := M 2 / r / r) ?_ hδ
    (fun v hv => hf.norm_add_sub_le hr hη.le (by decide) hx' (hin' hv) (lt_min_iff.mp hv).2.le)
  intro v w hv hw
  have hsum : ‖v+w‖ < ε := calc
    _ ≤ ‖v‖ + ‖w‖ := norm_add_le ..
    _ < ε/2 + ε/2 := add_lt_add (lt_min_iff.mp hv).1 (lt_min_iff.mp hw).1
    _ = ε := add_halves _
  have h := (hf.delta_norm hr (lt_min_iff.mp hw).2.le).norm_add_sub_le hr hη.le le_rfl
    ⟨hx', hin' hw⟩ ⟨hin' hv, by rw [add_assoc]; exact hin hsum⟩ (lt_min_iff.mp hv).2.le
  rw [← add_assoc, ← sub_sub, sub_sub_sub_cancel_right]
  refine h.trans_eq ?_
  ring

private theorem one [CompleteSpace F] (hf : AxBound 2 s r η M f) (hr : 0 < r) (hη : 0 < η)
    (hs : CubeDomain s) :
    DifferentiableOn ℝ f s ∧ ContinuousOn (fderivWithin ℝ f s) s :=
  let hd := fun _ hx => hf.differentiableAt hr hη hx
  extend_deriv hs (hf.uniformContinuousOn hr hη (by decide)) hd
    (((hf.mono interior_subset).deriv hr hη isOpen_interior hd).uniformContinuousOn hr hη le_rfl)

/-! ### Iteration -/

omit [NormedSpace ℝ E] in
theorem isometryEquiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hf : AxBound n s r η M f) (L : F ≃ₗᵢ[ℝ] G) :
    AxBound n s r η M (L ∘ f) := by
  intro b hd hm x hx hxs
  change ‖cdif b.axes (L (f x))‖ ≤ _
  rw [← map_cdif L b.axes (f x), L.norm_map]
  exact hf b hd hm x hx hxs

/-- Iterate the difference estimate as long as we can differentiate. -/
private theorem iter_aux (hf : AxBound n s r η M f) (hr : 0 < r) (hη : 0 < η)
    (hs : CubeDomain s) (hk : k ≤ n)
    (H : ∀ j < k,
      let g := iteratedFDerivWithin ℝ j f s
      AxBound (n-j) s r η (fun d => M (d+j) / r^j) g →
      DifferentiableOn ℝ g s ∧ ContinuousOn (fderivWithin ℝ g s) s) :
    AxBound (n-k) s r η (fun d => M (d+k) / r^k) (iteratedFDerivWithin ℝ k f s) := by
  induction k with
  | zero =>
    rw [iteratedFDerivWithin_zero_eq_comp]
    simp only [Nat.sub_zero, Nat.add_zero, pow_zero, div_one]
    exact hf.isometryEquiv _
  | succ k ih =>
    have h := ih (Nat.le_of_succ_le hk) (fun j hj => H j (Nat.lt_succ_of_lt hj))
    obtain ⟨hd, hc⟩ := H k (Nat.lt_succ_self k) h
    rw [iteratedFDerivWithin_succ_eq_comp_left]
    rw [show n-k = (n-(k+1))+1 by omega] at h
    refine isometryEquiv ((h.derivWithin hr hη hs hd hc).mono_M (fun d _ => ?_)) _
    rw [div_div]
    rw [pow_succ, Nat.add_right_comm d 1 k, Nat.add_assoc]

theorem iter_of_contDiffOn (hf : AxBound n s r η M f) (hr : 0 < r) (hη : 0 < η)
    (hs : CubeDomain s) (hc : ContDiffOn ℝ k f s) (hk : k ≤ n) :
    AxBound (n-k) s r η (fun d => M (d+k) / r^k) (iteratedFDerivWithin ℝ k f s) := by
  refine hf.iter_aux hr hη hs hk (fun j hj _ => ⟨?_, ?_⟩)
  · exact hc.differentiableOn_iteratedFDerivWithin (Nat.cast_lt.mpr hj) hs.uniqueDiffOn
  · rw [fderivWithin_iteratedFDerivWithin]
    exact (continuousMultilinearCurryLeftEquiv ℝ _ F).continuous.comp_continuousOn
      (hc.continuousOn_iteratedFDerivWithin (Nat.cast_le.mpr hj) hs.uniqueDiffOn)

/-- Sharp derivative bound from axial differences, if already smooth. -/
theorem deriv_le_of_contDiffOn (hf : AxBound n s r η M f) (hr : 0 < r) (hη : 0 < η)
    (hs : CubeDomain s) (hc : ContDiffOn ℝ k f s) (hk : k ≤ n) {x : E} (hx : x ∈ s) :
    ‖iteratedFDerivWithin ℝ k f s x‖ ≤ M k / r^k := by
  simpa only [Nat.zero_add] using (hf.iter_of_contDiffOn hr hη hs hc hk).norm_le hη.le hx

variable [CompleteSpace F]

theorem iter (hf : AxBound n s r η M f) (hr : 0 < r) (hη : 0 < η)
    (hs : CubeDomain s) (hk : k < n) :
    AxBound (n-k) s r η (fun d => M (d+k) / r^k) (iteratedFDerivWithin ℝ k f s) :=
  hf.iter_aux hr hη hs hk.le fun _ hj h => (h.of_le (by omega)).one hr hη hs

/-- Mixed difference criterion for regularity through order n − 1. -/
theorem contDiffOn (hf : AxBound n s r η M f) (hr : 0 < r) (hη : 0 < η)
    (hs : CubeDomain s) (hk : k < n) :
    ContDiffOn ℝ k f s := by
  refine (contDiffOn_iff_continuousOn_differentiableOn (n := k) hs.uniqueDiffOn).mpr ⟨?_, ?_⟩
  · intro j hj
    have hj' := (Nat.cast_le.mp hj).trans_lt hk
    exact ((hf.iter hr hη hs hj').uniformContinuousOn hr hη (Nat.sub_pos_of_lt hj')).continuousOn
  · intro j hj
    have hj' := Nat.cast_lt.mp hj
    exact (((hf.iter hr hη hs (hj'.trans hk)).of_le (by omega)).one hr hη hs).1

/-- Sharp derivative bound from axial differences. -/
theorem deriv_le (hf : AxBound n s r η M f) (hr : 0 < r) (hη : 0 < η)
    (hs : CubeDomain s) (hk : k < n) {x : E} (hx : x ∈ s) :
    ‖iteratedFDerivWithin ℝ k f s x‖ ≤ M k / r^k :=
  hf.deriv_le_of_contDiffOn hr hη hs (hf.contDiffOn hr hη hs hk) hk.le hx

end AxBound

/-! ### Affine differences bounded by derivatives -/

theorem hasDerivWithinAt_cdif {m : Finset ℕ} {u : Set ℝ} {t : ℝ}
    {y : Cu (ℝ → F)} {v : Cu F}
    (h : OnCube m (HasDerivWithinAt y v u t)) :
    HasDerivWithinAt (fun t => cdif m (y t)) (cdif m v) u t :=
  HasDerivWithinAt.fun_sum fun a ha =>
    (h.vertex (Finset.mem_powerset.mp ha)).const_smul ((-1:ℤ) ^ (m \ a).card)

theorem hasDerivWithinAt_edge {z v : E} (hd : DifferentiableOn ℝ f s)
    (h : MapsTo (fun t : ℝ => z + t • v) (Icc 0 1) s)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (fun t : ℝ => f (z+t • v)) (fderivWithin ℝ f s (z+t • v) v) (Icc 0 1) t :=
  (hd _ (h ht)).hasFDerivWithinAt.comp_hasDerivWithinAt
    (f := fun t : ℝ => z+t • v) (f' := v) t (by
      simpa only [one_smul, id_eq] using ((hasDerivWithinAt_id t (Icc 0 1)).smul_const v).const_add z) h

namespace Box

variable {b : Box} {r : ℝ} {x : Cu E}

/-- Peel one axis and use the mean value inequality for the remaining mixed difference. -/
theorem Aff.cdif_le_via_deriv (hx : b.Aff r x) (hxs : b.At (x ∈ s))
    (hs : Convex ℝ s) (hd : DifferentiableOn ℝ f s)
    {i : ℕ} (hi : i ∈ b.axes) {M : ℝ}
    (h : ∀ y : Cu E, (b.erase i).Aff r y → (b.erase i).At (y ∈ s) →
      ‖cdif (b.erase i).axes (fderivWithin ℝ f s y)‖ ≤ M) :
    ‖cdif b.axes (f x)‖ ≤ M * (r * b.len i) := by
  obtain ⟨v, hv, he⟩ := hx.edge hi
  obtain ⟨h0, h1⟩ := (onCube_erase hi).mp hxs
  let y : Cu (ℝ → E) := fun t => x + t • v
  have hy : (b.erase i).At (MapsTo y (Icc 0 1) s) := by
    intro j hj t ht
    have h' : cshift {i} x ∈ s := h1 hj
    have he' : cshift {i} x = x + v := he hj
    simpa only [he', add_sub_cancel_left] using hs.add_smul_sub_mem (h0 hj) h' ht
  let m := (b.erase i).axes
  let g t := cdif m (f (y t))
  let L t := cdif m (fderivWithin ℝ f s (y t))
  have d t (ht : t ∈ Icc 0 1) : HasDerivWithinAt g (L t v) (Icc 0 1) t := by
    rw [show L t v = cdif m (fderivWithin ℝ f s (y t) v) from
      map_cdif (ContinuousLinearMap.apply ℝ F v) _ _]
    exact hasDerivWithinAt_cdif fun _ hj => hasDerivWithinAt_edge hd (hy hj) ht
  have bd t (ht : t ∈ Icc 0 1) : ‖L t v‖ ≤ M * (r * b.len i) := by
    have hL : ‖L t‖ ≤ M := h (y t) ((hx.erase i).add_const _) fun _ hj => hy hj ht
    exact ((L t).le_opNorm v).trans
      (mul_le_mul hL hv (norm_nonneg _) ((norm_nonneg _).trans hL))
  have mv := (convex_Icc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le d bd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [sub_zero, norm_one, mul_one] at mv
  suffices cdif b.axes (f x) = g 1 - g 0 from this.symm ▸ mv
  rw [← Finset.insert_erase hi, cdif_insert (Finset.notMem_erase _ _)]
  refine congrArg₂ (· - ·) (cdif_congr ?_) (cdif_congr ?_)
  · intro j hj
    change f (cshift {i} x) = f (x + (1:ℝ) • v)
    rw [one_smul]
    exact congrArg f (he hj)
  · intro j _
    change f x = f (x + (0:ℝ) • v)
    rw [zero_smul, add_zero]

private theorem cdif_iter {n j : ℕ} (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (hc : ContDiffOn ℝ n f s) {M : ℝ}
    (h : ∀ z ∈ s, ‖iteratedFDerivWithin ℝ n f s z‖ ≤ M)
    (hx : b.Aff r x) (hxs : b.At (x ∈ s)) (he : j + b.dim = n) :
    ‖cdif b.axes (iteratedFDerivWithin ℝ j f s x)‖ ≤
      (M * r ^ b.dim) * b.step b.axes := by
  induction hb : b.dim using Nat.strong_induction_on generalizing b x j with
  | h k ih =>
    obtain ha | ⟨i, hi⟩ := b.axes.eq_empty_or_nonempty
    · have bz : b.dim = 0 := by simp [dim, ha]
      rw [bz, Nat.add_zero] at he
      rw [ha, cdif_empty, he, ← hb, bz, pow_zero, step_empty, mul_one, mul_one]
      exact h (vertex ∅ x) (hxs.vertex (Finset.empty_subset _))
    have hd := dim_erase_add_one hi
    have dj := hc.differentiableOn_iteratedFDerivWithin
      (m := j) (Nat.cast_lt.mpr (by omega)) hu
    let c := b.erase i
    let K := (M * r ^ c.dim) * c.step c.axes
    refine (hx.cdif_le_via_deriv hxs hs dj hi (M := K) ?_).trans_eq ?_
    · intro y hy hys
      rw [fderivWithin_iteratedFDerivWithin]
      simp only [Function.comp_apply]
      rw [← map_cdif _ _ (iteratedFDerivWithin ℝ (j+1) f s y),
        LinearIsometryEquiv.norm_map]
      exact ih (b.erase i).dim (by omega) hy hys (by omega) rfl
    · rw [← hb, ← hd, pow_succ, step_erase_axes hi]
      unfold K c
      ring

/-- Sharp estimate of a mixed difference by a derivative of the same order. -/
theorem Aff.cdif_le (hx : b.Aff r x) (hxs : b.At (x ∈ s))
    (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (hc : ContDiffOn ℝ b.dim f s) {M : ℝ}
    (h : ∀ z ∈ s, ‖iteratedFDerivWithin ℝ b.dim f s z‖ ≤ M) :
    ‖cdif b.axes (f x)‖ ≤ (M * r ^ b.dim) * b.step b.axes := by
  have h' := cdif_iter hs hu hc h hx hxs (Nat.zero_add _)
  rw [iteratedFDerivWithin_zero_eq_comp] at h'
  simp only [Function.comp_apply] at h'
  rwa [← map_cdif _ _ (f x), LinearIsometryEquiv.norm_map] at h'

end Box

theorem axBound_of_contDiffOn {n : ℕ} (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (hc : ContDiffOn ℝ n f s) {M : ℕ → ℝ}
    (h : ∀ k ≤ n, ∀ z ∈ s, ‖iteratedFDerivWithin ℝ k f s z‖ ≤ M k)
    (r η : ℝ) :
    AxBound n s r η (fun k => M k * r ^ k) f :=
  fun _ hd _ _ hx hxs => hx.cdif_le hxs hs hu (hc.of_le (Nat.cast_le.mpr hd)) (h _ hd)

theorem axBound_iff_of_contDiffOn {n : ℕ} {M : ℕ → ℝ} {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    (cv : Convex ℝ s) (hs : CubeDomain s) (hc : ContDiffOn ℝ n f s) :
    AxBound n s r η M f ↔
      ∀ k ≤ n, ∀ z ∈ s, ‖iteratedFDerivWithin ℝ k f s z‖ ≤ M k / r ^ k := by
  constructor
  · exact fun hf _ hk _ hx => hf.deriv_le_of_contDiffOn hr hη hs
      (hc.of_le (Nat.cast_le.mpr hk)) hk hx
  · exact fun h =>
      (axBound_of_contDiffOn cv hs.uniqueDiffOn hc h r η).mono_M fun _ _ =>
        (div_mul_cancel₀ _ (pow_pos hr _).ne').le

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
