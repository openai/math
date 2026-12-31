module

public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
public import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Hamiltonian flows

An autonomous flow driven by a symplectic (or Hamiltonian) vector field preserves
forms, with variable-time formula and application to sections on energy levels.

Variation of forms along smooth time-dependent maps (not necessarily flows). The
time derivative of the pullback of a closed two-form is the exterior derivative of
the flux form. Preservation also holds for time-dependent Hamiltonian flows.
We use curried families `f : ℝ → E → F` with `deriv` in time.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed Topology ContDiff

set_option maxSynthPendingDepth 3

/-! ## Autonomous flows -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

open Set Filter

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : E} {t : ℝ} {Ω : E → Bil E}

theorem d1_eq_zero_of_exact {α : E → Lin E ℝ} {H : E → ℝ}
    (hd : DifferentiableAt ℝ α x)
    (he : ∀ᶠ y in 𝓝 x, HasFDerivAt H (α y) y) : d1 α x = 0 := by
  refine bil_ext fun u v => ?_
  rw [d1_apply, second_derivative_symmetric_of_eventually_of_real he hd.hasFDerivAt u v, sub_self]
  rfl

theorem eq_of_hasDerivAt_zero {f : ℝ → E} {a b : ℝ}
    (h : ∀ s ∈ uIcc a b, HasDerivAt f 0 s) : f b = f a := by
  have hc := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (h s hs).hasDerivWithinAt)
    (C := 0) (by simp) left_mem_uIcc right_mem_uIcc
  simpa [sub_eq_zero] using hc

/-! ### Preservation by a flow -/

section
variable [CompleteSpace E] (X : VF E)

/-- Time derivative of form on transported vectors, as exterior derivative of the
infinitesimal contraction. -/
theorem hasDerivAt_flow_pair (ht : t ∈ X.times x)
    (hc : IsClosedAt Ω (X.flow t x)) (v w : E) :
    HasDerivAt (fun s => pull2 Ω (X.flow s) x v w)
      (pull2 (d1 (fun y => Ω y (X.vec y))) (X.flow t) x v w) t := by
  rw [pull2_apply, hc.d1_contraction ((X.contDiffAt_vec (X.flow_mem ht)).differentiableAt one_ne_zero)]
  simp only [pull2_apply]
  have hg := hc.diff.hasFDerivAt.comp_hasDerivAt (f := fun s => X.flow s x) t (X.hasDerivAt_flow ht)
  have hgv := hg.clm_apply (X.hasDerivAt_fderiv_flow_apply ht v)
  have h := hgv.clm_apply (X.hasDerivAt_fderiv_flow_apply ht w)
  simp only [Function.comp_apply, add_apply] at h
  exact h

theorem preserves_flow_arc (ht : t ∈ X.times x)
    (hc : ∀ s ∈ uIcc 0 t, IsClosedAt Ω (X.flow s x))
    (hd : ∀ s ∈ uIcc 0 t, d1 (fun y => Ω y (X.vec y)) (X.flow s x) = 0) :
    Preserves (Ω x) (Ω (X.flow t x)) (fderiv ℝ (X.flow t) x) := by
  rw [preserves_fderiv_iff]
  refine bil_ext fun v w => ?_
  calc
    _ = pull2 Ω (X.flow 0) x v w :=
      eq_of_hasDerivAt_zero (f := fun s => pull2 Ω (X.flow s) x v w) fun s hs =>
        (hasDerivAt_flow_pair X (X.uIcc_subset_times ht hs) (hc s hs) v w).congr_deriv (by
          rw [pull2_apply, hd s hs]
          rfl)
    _ = Ω x v w := by rw [pull2_apply, X.fderiv_flow_zero, X.flow_zero]; rfl

theorem preserves_flow
    (hc : ∀ y ∈ X.dom, IsClosedAt Ω y)
    (hd : ∀ y ∈ X.dom, d1 (fun z => Ω z (X.vec z)) y = 0)
    (ht : t ∈ X.times x) :
    Preserves (Ω x) (Ω (X.flow t x)) (fderiv ℝ (X.flow t) x) :=
  preserves_flow_arc X ht (fun _ hs => hc _ (X.flow_mem (X.uIcc_subset_times ht hs)))
    (fun _ hs => hd _ (X.flow_mem (X.uIcc_subset_times ht hs)))

theorem preserves_flow_hamilton {H : E → ℝ}
    (hc : ∀ y ∈ X.dom, IsClosedAt Ω y)
    (hh : ∀ y ∈ X.dom, HasFDerivAt H (Ω y (X.vec y)) y)
    (ht : t ∈ X.times x) :
    Preserves (Ω x) (Ω (X.flow t x)) (fderiv ℝ (X.flow t) x) :=
  preserves_flow X hc (fun y hy => d1_eq_zero_of_exact
    ((hc y hy).diff.clm_apply ((X.contDiffAt_vec hy).differentiableAt one_ne_zero))
    (eventually_mem_set.mpr (X.isOpen.mem_nhds hy) |>.mono hh)) ht

theorem preserves_flow_const {β : Bil E} {H : E → ℝ}
    (hs : IsSkew β) (hh : ∀ y ∈ X.dom, HasFDerivAt H (β (X.vec y)) y)
    (ht : t ∈ X.times x) : Preserves β β (fderiv ℝ (X.flow t) x) :=
  preserves_flow_hamilton X (fun _ _ => isClosedAt_const hs _) hh ht

end

/-! ### Variable time -/

theorem IsSkew.smul_add_pair {β : Bil E} (hs : IsSkew β) (a b : ℝ) (z v w : E) :
    β (a • z + v) (b • z + w) = β v w + (a * β z w - b * β z v) := by
  simp only [map_add, map_smul, add_apply, smul_apply, hs.self, mul_zero, smul_eq_mul, zero_add]
  rw [hs v z, mul_neg]
  abel

section
variable [CompleteSpace E] (X : VF E) {τ : F → ℝ} {f : F → E} {z : F}

/-- Derivative of the flowed map with variable time, brought inside the derivative of a
single time map. -/
theorem fderiv_time_flow (hd : DifferentiableAt ℝ τ z) (hf : DifferentiableAt ℝ f z)
    (ht : τ z ∈ X.times (f z)) (u : F) :
    fderiv ℝ (fun y => X.flow (τ y) (f y)) z u =
      fderiv ℝ (X.flow (τ z)) (f z) (fderiv ℝ τ z u • X.vec (f z) + fderiv ℝ f z u) := by
  let g := fun y => (τ y, f y)
  change fderiv ℝ (Function.uncurry X.flow ∘ g) z u = _
  have hg := hd.hasFDerivAt.prodMk hf.hasFDerivAt
  rw [((X.differentiableAt_flow ht).hasFDerivAt.comp (f := g) z hg).fderiv, comp_apply]
  change fderiv ℝ _ (τ z, f z) (fderiv ℝ τ z u, fderiv ℝ f z u) = _
  rw [X.fderiv_uncurry_flow ht, map_add, map_smul, X.fderiv_flow_vec ht]

theorem pull2_time_flow (hd : DifferentiableAt ℝ τ z) (hf : DifferentiableAt ℝ f z)
    (ht : τ z ∈ X.times (f z)) (hs : IsSkew (Ω (f z)))
    (hp : Preserves (Ω (f z)) (Ω (X.flow (τ z) (f z))) (fderiv ℝ (X.flow (τ z)) (f z))) :
    pull2 Ω (fun y => X.flow (τ y) (f y)) z =
      pull2 Ω f z + wedge1 (fderiv ℝ τ z) ((Ω (f z) (X.vec (f z))).comp (fderiv ℝ f z)) := by
  refine bil_ext fun u v => ?_
  rw [pull2_apply, fderiv_time_flow X hd hf ht, fderiv_time_flow X hd hf ht,
      hp, hs.smul_add_pair, add_apply, add_apply, pull2_apply, wedge1_apply, comp_apply, comp_apply]

theorem pull2_time_flow_hamilton {H : E → ℝ}
    (hc : ∀ y ∈ X.dom, IsClosedAt Ω y)
    (hh : ∀ y ∈ X.dom, HasFDerivAt H (Ω y (X.vec y)) y)
    (hd : DifferentiableAt ℝ τ z) (hf : DifferentiableAt ℝ f z)
    (ht : τ z ∈ X.times (f z)) :
    pull2 Ω (fun y => X.flow (τ y) (f y)) z =
      pull2 Ω f z + wedge1 (fderiv ℝ τ z) (fderiv ℝ (H ∘ f) z) := by
  rw [((hh _ (X.mem_dom ht)).comp z hf.hasFDerivAt).fderiv]
  exact pull2_time_flow X hd hf ht (hc _ (X.mem_dom ht)).skew (preserves_flow_hamilton X hc hh ht)

theorem wedge1_zero_right (a : Lin F ℝ) : wedge1 a 0 = 0 := by
  refine bil_ext fun u v => ?_
  simp only [wedge1_apply, zero_apply, mul_zero, sub_self]

theorem pull2_time_flow_energy {H : E → ℝ}
    (hc : ∀ y ∈ X.dom, IsClosedAt Ω y)
    (hh : ∀ y ∈ X.dom, HasFDerivAt H (Ω y (X.vec y)) y)
    (hd : DifferentiableAt ℝ τ z) (hf : DifferentiableAt ℝ f z)
    (ht : τ z ∈ X.times (f z)) {e : ℝ} (he : ∀ᶠ y in 𝓝 z, H (f y) = e) :
    pull2 Ω (fun y => X.flow (τ y) (f y)) z = pull2 Ω f z := by
  change H ∘ f =ᶠ[𝓝 z] (fun _ => e) at he
  rw [pull2_time_flow_hamilton X hc hh hd hf ht, he.fderiv_eq, fderiv_const_apply,
      wedge1_zero_right, add_zero]

omit [CompleteSpace E] in
theorem pull2_congr {g : F → E} (h : f =ᶠ[𝓝 z] g) :
    pull2 Ω f z = pull2 Ω g z := by rw [pull2, h.eq_of_nhds, h.fderiv_eq]; rfl

end

/-- Transit along trajectories to another section. -/
theorem preserves_transit {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace E] (X : VF E) {H : E → ℝ} {f : F → E} {g : G → E}
    {τ : F → ℝ} {T : F → G} {z : F}
    (hc : ∀ y ∈ X.dom, IsClosedAt Ω y)
    (hh : ∀ y ∈ X.dom, HasFDerivAt H (Ω y (X.vec y)) y)
    (hd : DifferentiableAt ℝ τ z) (hf : DifferentiableAt ℝ f z)
    (hT : DifferentiableAt ℝ T z) (hg : DifferentiableAt ℝ g (T z))
    (ht : τ z ∈ X.times (f z)) {e : ℝ} (he : ∀ᶠ y in 𝓝 z, H (f y) = e)
    (heq : ∀ᶠ y in 𝓝 z, X.flow (τ y) (f y) = g (T y)) :
    Preserves (pull2 Ω f z) (pull2 Ω g (T z)) (fderiv ℝ T z) := by
  rw [preserves_fderiv_iff, ← pull2_comp Ω hg hT, ← pull2_time_flow_energy X hc hh hd hf ht he]
  exact (pull2_congr heq).symm

end OAI.MathematicalPhysics.NewtonianGravity.Symp

/-! ## Variation of forms -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

open Set Filter
open Function (uncurry)

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : ℝ → E → F} {Ω : F → Bil F} {x : E} {t a b : ℝ} {m n : ℕ∞ω}

/-- Velocity along a family. -/
def vel (f : ℝ → E → F) (t : ℝ) (x : E) : F :=
  deriv (fun s => f s x) t

/-! ### Calculus with families -/

section
variable {g : E → F → G} {y : F}

theorem slice_diff (h : DifferentiableAt ℝ (uncurry g) (x, y)) :
    DifferentiableAt ℝ (g x) y :=
  h.comp (f := fun z => (x, z)) y ((differentiableAt_const x).prodMk differentiableAt_id)

theorem slice_cd (h : ContDiffAt ℝ n (uncurry g) (x, y)) :
    ContDiffAt ℝ n (g x) y :=
  h.comp (f := fun z => (x, z)) y (contDiffAt_const.prodMk contDiffAt_id)

theorem slice_fderiv (h : DifferentiableAt ℝ (uncurry g) (x, y)) (u : F) :
    fderiv ℝ (g x) y u = fderiv ℝ (uncurry g) (x, y) (0, u) :=
  DFunLike.congr_fun (fderiv_slice_right h) u

end

theorem eventually_diff {f' : E → F} (h : ContDiffAt ℝ n f' x) (hn : 1 ≤ n) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f' y :=
  ((h.of_le hn).eventually (by decide)).mono fun _ hy => hy.differentiableAt one_ne_zero

theorem vel_eq (hf : DifferentiableAt ℝ (uncurry f) (t, x)) :
    vel f t x = fderiv ℝ (uncurry f) (t, x) (1, 0) :=
  DFunLike.congr_fun (fderiv_slice_left hf) 1

theorem hasDerivAt_vel (hf : DifferentiableAt ℝ (uncurry f) (t, x)) :
    HasDerivAt (fun s => f s x) (vel f t x) t :=
  (hf.comp (f := fun s => (s, x)) t
    (differentiableAt_id.prodMk (differentiableAt_const _))).hasDerivAt

theorem fderiv_uncurry (hf : DifferentiableAt ℝ (uncurry f) (t, x)) (r : ℝ) (u : E) :
    fderiv ℝ (uncurry f) (t, x) (r, u) = r • vel f t x + fderiv ℝ (f t) x u := by
  rw [vel_eq hf, slice_fderiv hf, ← map_smul, ← map_add, Prod.smul_mk, smul_zero, smul_eq_mul,
      mul_one, Prod.mk_add_mk, add_zero, zero_add]

theorem contDiffAt_vel (hf : ContDiffAt ℝ n (uncurry f) (t, x)) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (uncurry (vel f)) (t, x) :=
  ((hf.fderiv_right hm).clm_apply (contDiffAt_const (c := (1, 0)))).congr_of_eventuallyEq
    ((eventually_diff hf (le_add_self.trans hm)).mono fun _ h => vel_eq h)

theorem contDiffAt_slice_fderiv {g : E → F → G} {y : F}
    (h : ContDiffAt ℝ n (uncurry g) (x, y)) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (uncurry fun a => fderiv ℝ (g a)) (x, y) :=
  ((h.fderiv_right hm).clm_comp (contDiffAt_const (c := inr ℝ E F))).congr_of_eventuallyEq
    ((eventually_diff h (le_add_self.trans hm)).mono fun _ h => fderiv_slice_right h)

theorem hasDerivAt_comp {g : ℝ → E} {g' : E}
    (hf : DifferentiableAt ℝ (uncurry f) (t, g t)) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f s (g s)) (vel f t (g t) + fderiv ℝ (f t) (g t) g') t := by
  have h := hf.hasFDerivAt.comp_hasDerivAt (f := fun s => (s, g s)) t
    ((hasDerivAt_id t).prodMk hg)
  exact h.congr_deriv (by rw [fderiv_uncurry hf, one_smul])

/-! ### Two-forms -/

/-- The instantaneous flux form: contract by velocity then pull back. -/
def flux (Ω : F → Bil F) (f : ℝ → E → F) (t : ℝ) (x : E) : Lin E ℝ :=
  (Ω (f t x) (vel f t x)).comp (fderiv ℝ (f t) x)

theorem flux_apply (Ω : F → Bil F) (f : ℝ → E → F) (t : ℝ) (x u : E) :
    flux Ω f t x u = Ω (f t x) (vel f t x) (fderiv ℝ (f t) x u) := rfl

theorem contDiffAt_flux (ho : ContDiffAt ℝ m Ω (f t x))
    (hf : ContDiffAt ℝ n (uncurry f) (t, x)) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (uncurry (flux Ω f)) (t, x) :=
  ((ho.comp (f := uncurry f) _ (hf.of_le (le_self_add.trans hm))).clm_apply
    (contDiffAt_vel hf hm)).clm_comp (contDiffAt_slice_fderiv hf hm)

/-- Flux is contraction of the full space-time pullback. -/
theorem flux_eq_mixed (hf : DifferentiableAt ℝ (uncurry f) (t, x)) (v : E) :
    flux Ω f t x v = pull2 Ω (uncurry f) (t, x) (1, 0) (0, v) := by
  rw [flux_apply, pull2_apply, vel_eq hf, slice_fderiv hf]
  rfl

private theorem mixed
    {σ : ℝ × E → Bil (ℝ × E)} (h : IsClosedAt σ (t, x))
    {α : E → Lin E ℝ}
    (hα : ∀ᶠ y in 𝓝 x, ∀ v, α y v = σ (t, y) (1, 0) (0, v)) :
    DifferentiableAt ℝ α x ∧ ∀ u v,
      HasDerivAt (fun s => σ (s, x) (0, u) (0, v)) (d1 α x u v) t := by
  have da : DifferentiableAt ℝ α x := by
    have hd := h.diff.clm_apply (differentiableAt_const (1, 0))
    exact ((slice_diff (g := fun s y => σ (s, y) (1, 0)) hd).clm_comp
      (differentiableAt_const (inr ℝ ℝ E))).congr_of_eventuallyEq
        (hα.mono fun _ hy => ContinuousLinearMap.ext hy)
  have diff a b : DifferentiableAt ℝ (fun z => σ z a b) (t, x) :=
    (h.diff.clm_apply (differentiableAt_const a)).clm_apply (differentiableAt_const b)
  have he u v : fderiv ℝ α x u v = fderiv ℝ σ (t, x) (0, u) (1, 0) (0, v) := by
    have e : (fun y => α y v) =ᶠ[𝓝 x] (fun y => σ (t, y) (1, 0) (0, v)) := hα.mono fun _ hy => hy v
    rw [← fderiv_eval_const da, e.fderiv_eq, ← fderiv_eval₂_const h.diff,
        fderiv_slice_right (diff (1, 0) (0, v))]
    rfl
  refine ⟨da, fun u v => ?_⟩
  have he' : d1 α x u v = fderiv ℝ σ (t, x) (1, 0) (0, u) (0, v) := by
    rw [d1_apply, he, he, (h.skew_fderiv (0, u)) (1, 0)]
    exact cancel (h.cyclic _ _ _)
  rw [he', ← fderiv_eval₂_const h.diff]
  exact (diff _ _).hasFDerivAt.comp_hasDerivAt (f := fun s => (s, x)) t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
where
  cancel {a b c : ℝ} (h : a + b + c = 0) : -b - c = a := by linear_combination -h

/-- Variation formula: time derivative of pullback is d of flux.
Apply exterior closedness of the full pullback to one time and two space directions. -/
theorem variation_pull2 (hc : IsClosedAt Ω (f t x))
    (hf : ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    DifferentiableAt ℝ (flux Ω f t) x ∧ ∀ u v,
      HasDerivAt (fun s => pull2 Ω (f s) x u v) (d1 (flux Ω f t) x u v) t := by
  have hd := eventually_diff hf (by decide)
  change IsClosedAt Ω (uncurry f (t, x)) at hc
  obtain ⟨h, he⟩ := mixed (α := flux Ω f t) (hc.pull2 hf)
    (((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hd).mono fun _ hy => flux_eq_mixed hy)
  refine ⟨h, fun u v => (he u v).congr_of_eventuallyEq ?_⟩
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hd] with s hs
  change DifferentiableAt ℝ _ (s, x) at hs
  rw [pull2_apply, pull2_apply, slice_fderiv hs, slice_fderiv hs]
  rfl

theorem d1_flux_eq_zero (hc : IsClosedAt Ω (f t x))
    (hf : ContDiffAt ℝ 2 (uncurry f) (t, x))
    {β : Bil E} (h : ∀ᶠ s in 𝓝 t, pull2 Ω (f s) x = β) :
    d1 (flux Ω f t) x = 0 :=
  bil_ext fun u v => ((variation_pull2 hc hf).2 u v).unique
    ((hasDerivAt_const t (β u v)).congr_of_eventuallyEq
      (h.mono fun _ hs => by simp only [hs]))

theorem pull2_eq_of_flux
    (hc : ∀ t ∈ uIcc a b, IsClosedAt Ω (f t x))
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry f) (t, x))
    (hd : ∀ t ∈ uIcc a b, d1 (flux Ω f t) x = 0) :
    pull2 Ω (f b) x = pull2 Ω (f a) x :=
  bil_ext fun u v => eq_of_hasDerivAt_zero (f := fun s => pull2 Ω (f s) x u v) fun t ht =>
    ((variation_pull2 (hc t ht) (hf t ht)).2 u v).congr_deriv (by rw [hd t ht]; rfl)

theorem hasFDerivAt_flux {H : F → ℝ} (hf : DifferentiableAt ℝ (f t) x)
    (hh : HasFDerivAt H (Ω (f t x) (vel f t x)) (f t x)) :
    HasFDerivAt (H ∘ f t) (flux Ω f t x) x :=
  hh.comp x hf.hasFDerivAt

/-- A time-dependent Hamiltonian system preserves the form. Here `f t x` need not
be the full flow: it suffices to have any smoothly varying solutions, and the
Hamiltonian equation only needs to hold on them. -/
theorem pull2_eq_of_hamilton {H : ℝ → F → ℝ}
    (hc : ∀ t ∈ uIcc a b, IsClosedAt Ω (f t x))
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry f) (t, x))
    (hh : ∀ t ∈ uIcc a b, ∀ᶠ y in 𝓝 x,
      HasFDerivAt (H t) (Ω (f t y) (vel f t y)) (f t y)) :
    pull2 Ω (f b) x = pull2 Ω (f a) x := by
  refine pull2_eq_of_flux hc hf fun t ht =>
    d1_eq_zero_of_exact (H := H t ∘ f t)
      (variation_pull2 (hc t ht) (hf t ht)).1 ?_
  filter_upwards [eventually_diff (slice_cd (hf t ht)) (by decide), hh t ht]
    with y hy he using hasFDerivAt_flux hy he

/-- Form preservation for a time-dependent Hamiltonian system with identity
initial condition. -/
theorem preserves_of_hamilton {f : ℝ → F → F} {x : F} {H : ℝ → F → ℝ}
    (hc : ∀ t ∈ uIcc a b, IsClosedAt Ω (f t x))
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry f) (t, x))
    (hh : ∀ t ∈ uIcc a b, ∀ᶠ y in 𝓝 x,
      HasFDerivAt (H t) (Ω (f t y) (vel f t y)) (f t y))
    (hi : f a =ᶠ[𝓝 x] id) :
    Preserves (Ω x) (Ω (f b x)) (fderiv ℝ (f b) x) := by
  rw [preserves_fderiv_iff, pull2_eq_of_hamilton hc hf hh, pull2_congr hi, pull2,
      fderiv_id, pull_id]
  rfl

end OAI.MathematicalPhysics.NewtonianGravity.Symp
