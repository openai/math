module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# First-order coordinate calculus

* Conversion between the derivative and partial derivatives
* Locality
* Chain rule
* Linear and algebraic operations
* Regularity of partial derivatives

The corresponding iterated-partials results are; the
Jacobian and matrix calculus; spacetime.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Filter Topology Set
open scoped ContDiff

variable {ι κ E F G : Type*} [DecidableEq ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {f g : (ι → ℝ) → F} {s t : Set (ι → ℝ)} {x : ι → ℝ} {i : ι}

/-! ### Locality -/

protected theorem Extensions.Filter.EventuallyEq.pd (h : f =ᶠ[𝓝 x] g) (i : ι) :
    pd i f =ᶠ[𝓝 x] pd i g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  rw [pd, pd, hy]

open Extensions

theorem Extensions.Filter.EventuallyEq.pd_eq (h : f =ᶠ[𝓝 x] g) :
    pd i f x = pd i g x :=
  (h.pd i).eq_of_nhds

protected theorem Extensions.Filter.EventuallyEq.pdWithin (h : f =ᶠ[𝓝[s] x] g) (i : ι) :
    pdWithin s i f =ᶠ[𝓝[s] x] pdWithin s i g := by
  filter_upwards [h.fderivWithin (𝕜 := ℝ)] with y hy
  rw [pdWithin, pdWithin, hy]

theorem Extensions.Filter.EventuallyEq.pdWithin_eq (h : f =ᶠ[𝓝[s] x] g) (hx : f x = g x) :
    pdWithin s i f x = pdWithin s i g x := by
  rw [pdWithin, pdWithin, h.fderivWithin_eq hx]

protected theorem Extensions.Set.EqOn.pdWithin (h : EqOn f g s) (i : ι) :
    EqOn (pdWithin s i f) (pdWithin s i g) s :=
  fun _ hx => (h.eventuallyEq.filter_mono inf_le_right).pdWithin_eq (h hx)

protected theorem Extensions.Set.EqOn.pd (h : EqOn f g s) (hs : IsOpen s) (i : ι) :
    EqOn (pd i f) (pd i g) s :=
  fun _ hx => (h.eventuallyEq_of_mem (hs.mem_nhds hx)).pd_eq

theorem pdWithin_eventually_congr_set (h : s =ᶠ[𝓝 x] t) :
    pdWithin s i f =ᶠ[𝓝 x] pdWithin t i f := by
  filter_upwards [fderivWithin_eventually_congr_set (𝕜 := ℝ) (f := f) h] with y hy
  rw [pdWithin, pdWithin, hy]

theorem pdWithin_congr_set (h : s =ᶠ[𝓝 x] t) :
    pdWithin s i f x = pdWithin t i f x :=
  (pdWithin_eventually_congr_set h).eq_of_nhds

theorem pdWithin_of_mem_nhds (hs : s ∈ 𝓝 x) :
    pdWithin s i f x = pd i f x := by
  rw [pdWithin, pd, fderivWithin_of_mem_nhds hs]

theorem pdWithin_of_isOpen (hs : IsOpen s) (hx : x ∈ s) :
    pdWithin s i f x = pd i f x :=
  pdWithin_of_mem_nhds (hs.mem_nhds hx)

theorem pdWithin_eq_pd (hs : UniqueDiffWithinAt ℝ s x) (hf : DifferentiableAt ℝ f x) :
    pdWithin s i f x = pd i f x := by
  rw [pdWithin, pd, fderivWithin_eq_fderiv hs hf]

protected theorem Extensions.HasFDerivAt.pd {f' : (ι → ℝ) →L[ℝ] F} (hf : HasFDerivAt f f' x) :
    pd i f x = f' (Pi.single i 1) := by
  rw [pd, hf.fderiv]

protected theorem Extensions.HasFDerivWithinAt.pdWithin {f' : (ι → ℝ) →L[ℝ] F}
    (hf : HasFDerivWithinAt f f' s x) (hs : UniqueDiffWithinAt ℝ s x) :
    pdWithin s i f x = f' (Pi.single i 1) := by
  rw [pdWithin, hf.fderivWithin hs]

/-! ### Identity, constants and linear maps -/

theorem pd_id : pd i id x = Pi.single i 1 := by
  rw [pd, fderiv_id]
  rfl

theorem pdWithin_id (hs : UniqueDiffWithinAt ℝ s x) :
    pdWithin s i id x = Pi.single i 1 := by
  rw [pdWithin, fderivWithin_id hs]
  rfl

theorem pd_const (c : F) : pd i (fun _ => c) x = 0 := by
  simp [pd]

theorem pdWithin_const (c : F) : pdWithin s i (fun _ => c) x = 0 := by
  simp [pdWithin]

theorem pd_zero : pd i (0 : (ι → ℝ) → F) x = 0 :=
  pd_const (0 : F)

theorem pdWithin_zero : pdWithin s i (0 : (ι → ℝ) → F) x = 0 :=
  pdWithin_const (0 : F)

theorem pd_clm (L : (ι → ℝ) →L[ℝ] F) :
    pd i L x = L (Pi.single i 1) :=
  L.hasFDerivAt.pd

theorem pdWithin_clm (hs : UniqueDiffWithinAt ℝ s x) (L : (ι → ℝ) →L[ℝ] F) :
    pdWithin s i L x = L (Pi.single i 1) :=
  L.hasFDerivWithinAt.pdWithin hs

/-! ### The derivative in terms of partial derivatives -/

variable [Fintype ι]

theorem sum_smul_single_one (v : ι → ℝ) :
    ∑ j, v j • Pi.single j (1 : ℝ) = v := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem clm_apply_eq_sum (L : (ι → ℝ) →L[ℝ] F) (v : ι → ℝ) :
    L v = ∑ i, v i • L (Pi.single i 1) := by
  conv_lhs => rw [← sum_smul_single_one v, map_sum]
  simp only [map_smul]

theorem fderiv_apply_eq_sum_pd (f : (ι → ℝ) → F) (x v : ι → ℝ) :
    fderiv ℝ f x v = ∑ i, v i • pd i f x :=
  clm_apply_eq_sum ..

theorem fderivWithin_apply_eq_sum_pdWithin (f : (ι → ℝ) → F)
    (s : Set (ι → ℝ)) (x v : ι → ℝ) :
    fderivWithin ℝ f s x v = ∑ i, v i • pdWithin s i f x :=
  clm_apply_eq_sum ..

theorem norm_clm_single_one_le (L : (ι → ℝ) →L[ℝ] F) (i : ι) :
    ‖L (Pi.single i 1)‖ ≤ ‖L‖ := by
  simpa only [Pi.norm_single, norm_one, mul_one] using L.le_opNorm (Pi.single i 1)

theorem norm_pd_le (i : ι) (f : (ι → ℝ) → F) (x : ι → ℝ) :
    ‖pd i f x‖ ≤ ‖fderiv ℝ f x‖ :=
  norm_clm_single_one_le ..

theorem norm_pdWithin_le (s : Set (ι → ℝ)) (i : ι) (f : (ι → ℝ) → F) (x : ι → ℝ) :
    ‖pdWithin s i f x‖ ≤ ‖fderivWithin ℝ f s x‖ :=
  norm_clm_single_one_le ..

theorem norm_clm_le_sum (L : (ι → ℝ) →L[ℝ] F) :
    ‖L‖ ≤ ∑ i, ‖L (Pi.single i 1)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  rw [clm_apply_eq_sum, mul_comm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (norm_smul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_le_pi_norm v i) (norm_nonneg _))

theorem norm_fderiv_le_sum_pd (f : (ι → ℝ) → F) (x : ι → ℝ) :
    ‖fderiv ℝ f x‖ ≤ ∑ i, ‖pd i f x‖ :=
  norm_clm_le_sum _

theorem norm_fderivWithin_le_sum_pdWithin (f : (ι → ℝ) → F) (s : Set (ι → ℝ)) (x : ι → ℝ) :
    ‖fderivWithin ℝ f s x‖ ≤ ∑ i, ‖pdWithin s i f x‖ :=
  norm_clm_le_sum _

/-! ### Chain rule -/

theorem pd_comp {g : F → G} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) :
    pd i (g ∘ f) x = fderiv ℝ g (f x) (pd i f x) := by
  rw [pd, fderiv_comp x hg hf]
  rfl

theorem pd_fun_comp {g : F → G} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => g (f y)) x = fderiv ℝ g (f x) (pd i f x) :=
  pd_comp hg hf

theorem pdWithin_comp {g : F → G} {u : Set F} (hs : UniqueDiffWithinAt ℝ s x)
    (hg : DifferentiableWithinAt ℝ g u (f x)) (hf : DifferentiableWithinAt ℝ f s x)
    (hm : MapsTo f s u) :
    pdWithin s i (g ∘ f) x = fderivWithin ℝ g u (f x) (pdWithin s i f x) := by
  rw [pdWithin, fderivWithin_comp x hg hf hm hs]
  rfl

theorem pdWithin_comp_of_differentiableAt {g : F → G} (hs : UniqueDiffWithinAt ℝ s x)
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableWithinAt ℝ f s x) :
    pdWithin s i (g ∘ f) x = fderiv ℝ g (f x) (pdWithin s i f x) := by
  rw [pdWithin, fderiv_comp_fderivWithin x hg hf hs]
  rfl

theorem pd_clm_comp (L : F →L[ℝ] G) (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => L (f y)) x = L (pd i f x) :=
  (L.hasFDerivAt.comp x hf.hasFDerivAt).pd

theorem pdWithin_clm_comp (hs : UniqueDiffWithinAt ℝ s x) (L : F →L[ℝ] G)
    (hf : DifferentiableWithinAt ℝ f s x) :
    pdWithin s i (fun y => L (f y)) x = L (pdWithin s i f x) :=
  (L.hasFDerivAt.comp_hasFDerivWithinAt x hf.hasFDerivWithinAt).pdWithin hs

/-! ### Products, tuples and projections -/

theorem pd_prodMk {g : (ι → ℝ) → G} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => (f y, g y)) x = (pd i f x, pd i g x) :=
  (hf.hasFDerivAt.prodMk hg.hasFDerivAt).pd

theorem pdWithin_prodMk {g : (ι → ℝ) → G} (hs : UniqueDiffWithinAt ℝ s x)
    (hf : DifferentiableWithinAt ℝ f s x) (hg : DifferentiableWithinAt ℝ g s x) :
    pdWithin s i (fun y => (f y, g y)) x = (pdWithin s i f x, pdWithin s i g x) :=
  (hf.hasFDerivWithinAt.prodMk hg.hasFDerivWithinAt).pdWithin hs

theorem pd_fst {f : (ι → ℝ) → F × G} (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => (f y).1) x = (pd i f x).1 :=
  pd_clm_comp (ContinuousLinearMap.fst ℝ F G) hf

theorem pdWithin_fst {f : (ι → ℝ) → F × G} (hs : UniqueDiffWithinAt ℝ s x)
    (hf : DifferentiableWithinAt ℝ f s x) :
    pdWithin s i (fun y => (f y).1) x = (pdWithin s i f x).1 :=
  pdWithin_clm_comp hs (ContinuousLinearMap.fst ℝ F G) hf

theorem pd_snd {f : (ι → ℝ) → F × G} (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => (f y).2) x = (pd i f x).2 :=
  pd_clm_comp (ContinuousLinearMap.snd ℝ F G) hf

theorem pdWithin_snd {f : (ι → ℝ) → F × G} (hs : UniqueDiffWithinAt ℝ s x)
    (hf : DifferentiableWithinAt ℝ f s x) :
    pdWithin s i (fun y => (f y).2) x = (pdWithin s i f x).2 :=
  pdWithin_clm_comp hs (ContinuousLinearMap.snd ℝ F G) hf

section Pi

variable {H : κ → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, NormedSpace ℝ (H j)]
  {φ : ∀ j, (ι → ℝ) → H j} {Φ : (ι → ℝ) → ∀ j, H j}

theorem pd_pi (h : ∀ j, DifferentiableAt ℝ (φ j) x) :
    pd i (fun y j => φ j y) x = fun j => pd i (φ j) x := by
  rw [pd, fderiv_pi h]
  rfl

theorem pdWithin_pi (hs : UniqueDiffWithinAt ℝ s x)
    (h : ∀ j, DifferentiableWithinAt ℝ (φ j) s x) :
    pdWithin s i (fun y j => φ j y) x = fun j => pdWithin s i (φ j) x := by
  rw [pdWithin, fderivWithin_pi h hs]
  rfl

theorem pd_apply (h : DifferentiableAt ℝ Φ x) (j : κ) :
    pd i (fun y => Φ y j) x = pd i Φ x j := by
  rw [pd, fderiv_apply h]
  rfl

theorem pdWithin_apply (hs : UniqueDiffWithinAt ℝ s x)
    (h : DifferentiableWithinAt ℝ Φ s x) (j : κ) :
    pdWithin s i (fun y => Φ y j) x = pdWithin s i Φ x j := by
  rw [pdWithin, fderivWithin_apply h hs]
  rfl

end Pi

theorem pd_proj (j : ι) :
    pd i (fun y => y j) x = if j = i then 1 else 0 := by
  exact (pd_apply (Φ := id) differentiableAt_id j).trans (by rw [pd_id, Pi.single_apply])

theorem pdWithin_proj (hs : UniqueDiffWithinAt ℝ s x) (j : ι) :
    pdWithin s i (fun y => y j) x = if j = i then 1 else 0 := by
  exact (pdWithin_apply hs (Φ := id) differentiableWithinAt_id j).trans
    (by rw [pdWithin_id hs, Pi.single_apply])

/-! ### Sums -/

theorem pd_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (f + g) x = pd i f x + pd i g x := by
  rw [pd, fderiv_add hf hg]
  rfl

theorem pd_fun_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y + g y) x = pd i f x + pd i g x :=
  pd_add hf hg

theorem pdWithin_add (hs : UniqueDiffWithinAt ℝ s x)
    (hf : DifferentiableWithinAt ℝ f s x) (hg : DifferentiableWithinAt ℝ g s x) :
    pdWithin s i (f + g) x = pdWithin s i f x + pdWithin s i g x := by
  rw [pdWithin, fderivWithin_add hs hf hg]
  rfl

theorem pdWithin_fun_add (hs : UniqueDiffWithinAt ℝ s x)
    (hf : DifferentiableWithinAt ℝ f s x) (hg : DifferentiableWithinAt ℝ g s x) :
    pdWithin s i (fun y => f y + g y) x = pdWithin s i f x + pdWithin s i g x :=
  pdWithin_add hs hf hg

theorem pd_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (f - g) x = pd i f x - pd i g x := by
  rw [pd, fderiv_sub hf hg]
  rfl

theorem pd_fun_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y - g y) x = pd i f x - pd i g x :=
  pd_sub hf hg

theorem pdWithin_sub (hs : UniqueDiffWithinAt ℝ s x)
    (hf : DifferentiableWithinAt ℝ f s x) (hg : DifferentiableWithinAt ℝ g s x) :
    pdWithin s i (f - g) x = pdWithin s i f x - pdWithin s i g x := by
  rw [pdWithin, fderivWithin_sub hs hf hg]
  rfl

theorem pdWithin_fun_sub (hs : UniqueDiffWithinAt ℝ s x)
    (hf : DifferentiableWithinAt ℝ f s x) (hg : DifferentiableWithinAt ℝ g s x) :
    pdWithin s i (fun y => f y - g y) x = pdWithin s i f x - pdWithin s i g x :=
  pdWithin_sub hs hf hg

theorem pd_neg : pd i (-f) x = -pd i f x := by
  rw [pd, fderiv_neg]
  rfl

theorem pd_fun_neg : pd i (fun y => -f y) x = -pd i f x :=
  pd_neg

theorem pdWithin_neg (hs : UniqueDiffWithinAt ℝ s x) :
    pdWithin s i (-f) x = -pdWithin s i f x := by
  rw [pdWithin, fderivWithin_neg hs]
  rfl

theorem pdWithin_fun_neg (hs : UniqueDiffWithinAt ℝ s x) :
    pdWithin s i (fun y => -f y) x = -pdWithin s i f x :=
  pdWithin_neg hs

section Sum

variable {u : Finset κ} {φ : κ → (ι → ℝ) → F}

theorem pd_sum (h : ∀ j ∈ u, DifferentiableAt ℝ (φ j) x) :
    pd i (∑ j ∈ u, φ j) x = ∑ j ∈ u, pd i (φ j) x := by
  rw [pd, fderiv_sum h, sum_apply]
  rfl

theorem pdWithin_sum (hs : UniqueDiffWithinAt ℝ s x)
    (h : ∀ j ∈ u, DifferentiableWithinAt ℝ (φ j) s x) :
    pdWithin s i (∑ j ∈ u, φ j) x = ∑ j ∈ u, pdWithin s i (φ j) x := by
  rw [pdWithin, fderivWithin_sum hs h, sum_apply]
  rfl

theorem pd_fun_sum (h : ∀ j ∈ u, DifferentiableAt ℝ (φ j) x) :
    pd i (fun y => ∑ j ∈ u, φ j y) x = ∑ j ∈ u, pd i (φ j) x := by
  rw [pd, fderiv_fun_sum h, sum_apply]
  rfl

theorem pdWithin_fun_sum (hs : UniqueDiffWithinAt ℝ s x)
    (h : ∀ j ∈ u, DifferentiableWithinAt ℝ (φ j) s x) :
    pdWithin s i (fun y => ∑ j ∈ u, φ j y) x = ∑ j ∈ u, pdWithin s i (φ j) x := by
  rw [pdWithin, fderivWithin_fun_sum hs h, sum_apply]
  rfl

end Sum

theorem pd_add_const (c : F) : pd i (fun y => f y + c) x = pd i f x := by
  rw [pd, fderiv_add_const, pd]

theorem pdWithin_add_const (c : F) :
    pdWithin s i (fun y => f y + c) x = pdWithin s i f x := by
  rw [pdWithin, fderivWithin_add_const, pdWithin]

theorem pd_const_add (c : F) : pd i (fun y => c + f y) x = pd i f x := by
  rw [pd, fderiv_const_add, pd]

theorem pdWithin_const_add (c : F) :
    pdWithin s i (fun y => c + f y) x = pdWithin s i f x := by
  rw [pdWithin, fderivWithin_const_add, pdWithin]

theorem pd_sub_const (c : F) : pd i (fun y => f y - c) x = pd i f x := by
  rw [pd, fderiv_sub_const, pd]

theorem pdWithin_sub_const (c : F) :
    pdWithin s i (fun y => f y - c) x = pdWithin s i f x := by
  rw [pdWithin, fderivWithin_sub_const, pdWithin]

/-! ### Products -/

theorem pd_bilinear (B : E →L[ℝ] F →L[ℝ] G) {f : (ι → ℝ) → E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => B (f y) (g y)) x =
      B (pd i f x) (g x) + B (f x) (pd i g x) := by
  rw [add_comm]
  exact (B.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).pd

theorem pdWithin_bilinear (hs : UniqueDiffWithinAt ℝ s x)
    (B : E →L[ℝ] F →L[ℝ] G) {f : (ι → ℝ) → E}
    (hf : DifferentiableWithinAt ℝ f s x) (hg : DifferentiableWithinAt ℝ g s x) :
    pdWithin s i (fun y => B (f y) (g y)) x =
      B (pdWithin s i f x) (g x) + B (f x) (pdWithin s i g x) := by
  rw [add_comm]
  exact (B.hasFDerivWithinAt_of_bilinear
    hf.hasFDerivWithinAt hg.hasFDerivWithinAt).pdWithin hs

section SMul

variable {c : (ι → ℝ) → ℝ}

theorem pd_const_smul (c : ℝ) :
    pd i (c • f) x = c • pd i f x := by
  rw [pd, fderiv_const_smul_field]
  rfl

theorem pd_fun_const_smul (c : ℝ) :
    pd i (fun y => c • f y) x = c • pd i f x :=
  pd_const_smul c

theorem pdWithin_const_smul (hs : UniqueDiffWithinAt ℝ s x) (c : ℝ) :
    pdWithin s i (c • f) x = c • pdWithin s i f x := by
  rw [pdWithin, fderivWithin_const_smul_field c hs]
  rfl

theorem pdWithin_fun_const_smul (hs : UniqueDiffWithinAt ℝ s x) (c : ℝ) :
    pdWithin s i (fun y => c • f y) x = c • pdWithin s i f x :=
  pdWithin_const_smul hs c

theorem pd_smul_const (hc : DifferentiableAt ℝ c x) (v : F) :
    pd i (fun y => c y • v) x = pd i c x • v :=
  pd_clm_comp ((ContinuousLinearMap.lsmul ℝ ℝ).flip v) hc

theorem pdWithin_smul_const (hs : UniqueDiffWithinAt ℝ s x)
    (hc : DifferentiableWithinAt ℝ c s x) (v : F) :
    pdWithin s i (fun y => c y • v) x = pdWithin s i c x • v :=
  pdWithin_clm_comp hs ((ContinuousLinearMap.lsmul ℝ ℝ).flip v) hc

theorem pd_smul (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x) :
    pd i (c • f) x = pd i c x • f x + c x • pd i f x :=
  pd_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hc hf

theorem pd_fun_smul (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => c y • f y) x = pd i c x • f x + c x • pd i f x :=
  pd_smul hc hf

theorem pdWithin_smul (hs : UniqueDiffWithinAt ℝ s x)
    (hc : DifferentiableWithinAt ℝ c s x) (hf : DifferentiableWithinAt ℝ f s x) :
    pdWithin s i (c • f) x = pdWithin s i c x • f x + c x • pdWithin s i f x :=
  pdWithin_bilinear hs (ContinuousLinearMap.lsmul ℝ ℝ) hc hf

theorem pdWithin_fun_smul (hs : UniqueDiffWithinAt ℝ s x)
    (hc : DifferentiableWithinAt ℝ c s x) (hf : DifferentiableWithinAt ℝ f s x) :
    pdWithin s i (fun y => c y • f y) x = pdWithin s i c x • f x + c x • pdWithin s i f x :=
  pdWithin_smul hs hc hf

end SMul

section Mul

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {a b : (ι → ℝ) → R}

theorem pd_mul (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    pd i (a * b) x = pd i a x * b x + a x * pd i b x :=
  pd_bilinear (ContinuousLinearMap.mul ℝ R) ha hb

theorem pd_fun_mul (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    pd i (fun y => a y * b y) x = pd i a x * b x + a x * pd i b x :=
  pd_mul ha hb

theorem pdWithin_mul (hs : UniqueDiffWithinAt ℝ s x)
    (ha : DifferentiableWithinAt ℝ a s x) (hb : DifferentiableWithinAt ℝ b s x) :
    pdWithin s i (a * b) x = pdWithin s i a x * b x + a x * pdWithin s i b x :=
  pdWithin_bilinear hs (ContinuousLinearMap.mul ℝ R) ha hb

theorem pdWithin_fun_mul (hs : UniqueDiffWithinAt ℝ s x)
    (ha : DifferentiableWithinAt ℝ a s x) (hb : DifferentiableWithinAt ℝ b s x) :
    pdWithin s i (fun y => a y * b y) x = pdWithin s i a x * b x + a x * pdWithin s i b x :=
  pdWithin_mul hs ha hb

end Mul

theorem pd_const_mul {f : (ι → ℝ) → ℝ} (c : ℝ) :
    pd i (fun y => c * f y) x = c * pd i f x :=
  pd_fun_const_smul c

theorem pdWithin_const_mul {f : (ι → ℝ) → ℝ} (hs : UniqueDiffWithinAt ℝ s x) (c : ℝ) :
    pdWithin s i (fun y => c * f y) x = c * pdWithin s i f x :=
  pdWithin_fun_const_smul hs c

theorem pd_clm_apply {f : (ι → ℝ) → F →L[ℝ] G}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y (g y)) x =
      pd i f x (g x) + f x (pd i g x) :=
  pd_bilinear (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hf hg

theorem pdWithin_clm_apply {f : (ι → ℝ) → F →L[ℝ] G} (hs : UniqueDiffWithinAt ℝ s x)
    (hf : DifferentiableWithinAt ℝ f s x) (hg : DifferentiableWithinAt ℝ g s x) :
    pdWithin s i (fun y => f y (g y)) x =
      pdWithin s i f x (g x) + f x (pdWithin s i g x) :=
  pdWithin_bilinear hs (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hf hg

/-! ### Regularity -/

variable {m n : WithTop ℕ∞}

protected theorem Extensions.ContDiffWithinAt.pdWithin (hf : ContDiffWithinAt ℝ n f s x)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (i : ι) (hmn : m + 1 ≤ n) :
    ContDiffWithinAt ℝ m (pdWithin s i f) s x :=
  (hf.fderivWithin_right hs hmn hx).clm_apply (contDiffWithinAt_const (c := Pi.single i 1))

protected theorem Extensions.ContDiffOn.pdWithin (hf : ContDiffOn ℝ n f s)
    (hs : UniqueDiffOn ℝ s) (i : ι) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (pdWithin s i f) s :=
  fun _ hx => (hf _ hx).pdWithin hs hx i hmn

protected theorem Extensions.ContDiffAt.pd (hf : ContDiffAt ℝ n f x)
    (i : ι) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (pd i f) x :=
  (hf.fderiv_right hmn).clm_apply (contDiffAt_const (c := Pi.single i 1))

protected theorem Extensions.ContDiffOn.pd (hf : ContDiffOn ℝ n f s)
    (hs : IsOpen s) (i : ι) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (pd i f) s :=
  hs.contDiffOn_iff.mpr fun _ hx => (hs.contDiffOn_iff.mp hf hx).pd i hmn

protected theorem Extensions.ContDiff.pd (hf : ContDiff ℝ n f)
    (i : ι) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (pd i f) :=
  contDiff_iff_contDiffAt.mpr fun _ => hf.contDiffAt.pd i hmn

protected theorem Extensions.ContDiffWithinAt.pdsWithin (hf : ContDiffWithinAt ℝ n f s x)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (l : List ι) (hmn : m + l.length ≤ n) :
    ContDiffWithinAt ℝ m (pdsWithin s l f) s x := by
  induction l generalizing m with
  | nil => exact hf.of_le (by simpa only [List.length_nil, Nat.cast_zero, add_zero] using hmn)
  | cons i l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ 1, ← add_assoc] at hmn
    exact (ih hmn).pdWithin hs hx i le_rfl

protected theorem Extensions.ContDiffOn.pdsWithin (hf : ContDiffOn ℝ n f s)
    (hs : UniqueDiffOn ℝ s) (l : List ι) (hmn : m + l.length ≤ n) :
    ContDiffOn ℝ m (pdsWithin s l f) s :=
  fun _ hx => (hf _ hx).pdsWithin hs hx l hmn

protected theorem Extensions.ContDiffAt.pds (hf : ContDiffAt ℝ n f x)
    (l : List ι) (hmn : m + l.length ≤ n) :
    ContDiffAt ℝ m (pds l f) x := by
  rw [← contDiffWithinAt_univ] at hf ⊢
  rw [← pdsWithin_univ]
  exact hf.pdsWithin uniqueDiffOn_univ (mem_univ _) l hmn

protected theorem Extensions.ContDiffOn.pds (hf : ContDiffOn ℝ n f s)
    (hs : IsOpen s) (l : List ι) (hmn : m + l.length ≤ n) :
    ContDiffOn ℝ m (pds l f) s :=
  hs.contDiffOn_iff.mpr fun _ hx => (hs.contDiffOn_iff.mp hf hx).pds l hmn

protected theorem Extensions.ContDiff.pds (hf : ContDiff ℝ n f)
    (l : List ι) (hmn : m + l.length ≤ n) :
    ContDiff ℝ m (pds l f) :=
  contDiff_iff_contDiffAt.mpr fun _ => hf.contDiffAt.pds l hmn

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
