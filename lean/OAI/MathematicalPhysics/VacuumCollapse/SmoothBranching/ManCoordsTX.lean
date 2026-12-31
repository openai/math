module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Spacetime calculus

Basic lemmas for `tx t x`, packaging spacetime coordinates (first time then space),
and `sp`, spatial projection.

* Algebra and norms
* Continuity and smoothness (`hf.tx hg`, `hf.sp`)
* First-order derivatives
* `hasDerivAt_tx_left`, `pd_tx_right`: spacetime partials agree with
  derivatives of the restrictions (to fixed position / fixed time respectively)
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Extensions

variable {n : ℕ}

def spCLM (n : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (txCLE n).symm.toContinuousLinearMap

section algebra

variable (t s : ℝ) (x y : Fin n → ℝ) (z w : Fin (n + 1) → ℝ)

lemma spCLM_apply : spCLM n z = sp z := rfl

@[simp] lemma tx_zero_zero : tx (n := n) 0 0 = 0 :=
  map_zero (txCLE n)

lemma tx_add : tx (t + s) (x + y) = tx t x + tx s y :=
  map_add (txCLE n) (t, x) (s, y)

lemma tx_neg : tx (-t) (-x) = -tx t x :=
  map_neg (txCLE n) (t, x)

lemma tx_sub : tx (t - s) (x - y) = tx t x - tx s y :=
  map_sub (txCLE n) (t, x) (s, y)

lemma tx_smul (a : ℝ) : tx (a * t) (a • x) = a • tx t x :=
  map_smul (txCLE n) a (t, x)

@[simp] lemma sp_zero : sp (n := n) 0 = 0 := rfl

lemma sp_add : sp (z + w) = sp z + sp w := rfl

lemma sp_neg : sp (-z) = -sp z := rfl

lemma sp_sub : sp (z - w) = sp z - sp w := rfl

lemma sp_smul (a : ℝ) : sp (a • z) = a • sp z := rfl

lemma tx_single_zero : tx (n := n) t 0 = Pi.single 0 t := by
  ext i
  cases i using Fin.cases <;> simp

lemma tx_single_succ (i : Fin n) : tx 0 (Pi.single i t) = Pi.single i.succ t := by
  ext j
  cases j using Fin.cases <;> simp [Pi.single_apply, Ne.symm (Fin.succ_ne_zero i)]

lemma sp_single_zero : sp (n := n) (Pi.single 0 t) = 0 := by
  rw [← tx_single_zero, sp_tx]

lemma sp_single_succ (i : Fin n) : sp (Pi.single i.succ t) = Pi.single i t := by
  rw [← tx_single_succ, sp_tx]

lemma norm_sp_le : ‖sp z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm z i.succ

lemma norm_tx : ‖tx t x‖ = max ‖t‖ ‖x‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))]
    intro i
    cases i using Fin.cases
    · exact le_max_left _ _
    · rw [tx_succ]
      exact (norm_le_pi_norm x _).trans (le_max_right _ _)
  · exact max_le (norm_le_pi_norm (tx t x) 0)
      (by simpa only [sp_tx] using norm_sp_le (tx t x))

lemma dist_sp_le : dist (sp z) (sp w) ≤ dist z w := by
  rw [dist_eq_norm, dist_eq_norm, ← sp_sub]
  exact norm_sp_le _

lemma dist_tx : dist (tx t x) (tx s y) = max (dist t s) (dist x y) := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← tx_sub, norm_tx]

end algebra

/-! ### Regularity -/

variable {m : WithTop ℕ∞}

section

variable {E : Type*} [TopologicalSpace E]
variable {f : E → ℝ} {g : E → Fin n → ℝ} {h : E → Fin (n + 1) → ℝ} {a : E} {s : Set E}

lemma continuous_sp : Continuous (sp (n := n)) :=
  (spCLM n).continuous

protected lemma Extensions.Continuous.tx
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => tx (f x) (g x)) :=
  (txCLE n).continuous.comp (hf.prodMk hg)

protected lemma Extensions.Continuous.sp (hh : Continuous h) :
    Continuous (fun x => sp (h x)) :=
  continuous_sp.comp hh

protected lemma Extensions.ContinuousAt.tx
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x => tx (f x) (g x)) a :=
  (txCLE n).continuous.continuousAt.comp (hf.prodMk hg)

protected lemma Extensions.ContinuousAt.sp (hh : ContinuousAt h a) :
    ContinuousAt (fun x => sp (h x)) a :=
  continuous_sp.continuousAt.comp hh

protected lemma Extensions.ContinuousOn.tx
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => tx (f x) (g x)) s :=
  (txCLE n).continuous.comp_continuousOn (hf.prodMk hg)

protected lemma Extensions.ContinuousOn.sp (hh : ContinuousOn h s) :
    ContinuousOn (fun x => sp (h x)) s :=
  continuous_sp.comp_continuousOn hh

protected lemma Extensions.ContinuousWithinAt.tx
    (hf : ContinuousWithinAt f s a) (hg : ContinuousWithinAt g s a) :
    ContinuousWithinAt (fun x => tx (f x) (g x)) s a :=
  (txCLE n).continuous.continuousAt.comp_continuousWithinAt (hf.prodMk hg)

protected lemma Extensions.ContinuousWithinAt.sp (hh : ContinuousWithinAt h s a) :
    ContinuousWithinAt (fun x => sp (h x)) s a :=
  continuous_sp.continuousAt.comp_continuousWithinAt hh

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {g : E → Fin n → ℝ} {h : E → Fin (n + 1) → ℝ} {a : E} {s : Set E}

lemma differentiable_sp : Differentiable ℝ (sp (n := n)) :=
  (spCLM n).differentiable

protected lemma Extensions.Differentiable.tx
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ (fun x => tx (f x) (g x)) :=
  (txCLE n).differentiable.comp (hf.prodMk hg)

protected lemma Extensions.Differentiable.sp (hh : Differentiable ℝ h) :
    Differentiable ℝ (fun x => sp (h x)) :=
  differentiable_sp.comp hh

protected lemma Extensions.DifferentiableAt.tx
    (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a) :
    DifferentiableAt ℝ (fun x => tx (f x) (g x)) a :=
  (txCLE n).differentiable.differentiableAt.comp a (hf.prodMk hg)

protected lemma Extensions.DifferentiableAt.sp (hh : DifferentiableAt ℝ h a) :
    DifferentiableAt ℝ (fun x => sp (h x)) a :=
  differentiable_sp.differentiableAt.comp a hh

protected lemma Extensions.DifferentiableOn.tx
    (hf : DifferentiableOn ℝ f s) (hg : DifferentiableOn ℝ g s) :
    DifferentiableOn ℝ (fun x => tx (f x) (g x)) s :=
  (txCLE n).differentiable.comp_differentiableOn (hf.prodMk hg)

protected lemma Extensions.DifferentiableOn.sp (hh : DifferentiableOn ℝ h s) :
    DifferentiableOn ℝ (fun x => sp (h x)) s :=
  differentiable_sp.comp_differentiableOn hh

protected lemma Extensions.DifferentiableWithinAt.tx
    (hf : DifferentiableWithinAt ℝ f s a) (hg : DifferentiableWithinAt ℝ g s a) :
    DifferentiableWithinAt ℝ (fun x => tx (f x) (g x)) s a :=
  (txCLE n).differentiable.differentiableAt.comp_differentiableWithinAt a (hf.prodMk hg)

protected lemma Extensions.DifferentiableWithinAt.sp (hh : DifferentiableWithinAt ℝ h s a) :
    DifferentiableWithinAt ℝ (fun x => sp (h x)) s a :=
  differentiable_sp.differentiableAt.comp_differentiableWithinAt a hh

lemma contDiff_sp : ContDiff ℝ m (sp (n := n)) :=
  (spCLM n).contDiff

protected lemma Extensions.ContDiff.tx
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (fun x => tx (f x) (g x)) :=
  (txCLE n).contDiff.comp (hf.prodMk hg)

protected lemma Extensions.ContDiff.sp (hh : ContDiff ℝ m h) :
    ContDiff ℝ m (fun x => sp (h x)) :=
  contDiff_sp.comp hh

protected lemma Extensions.ContDiffAt.tx
    (hf : ContDiffAt ℝ m f a) (hg : ContDiffAt ℝ m g a) :
    ContDiffAt ℝ m (fun x => tx (f x) (g x)) a :=
  (txCLE n).contDiff.comp_contDiffAt a (hf.prodMk hg)

protected lemma Extensions.ContDiffAt.sp (hh : ContDiffAt ℝ m h a) :
    ContDiffAt ℝ m (fun x => sp (h x)) a :=
  contDiff_sp.comp_contDiffAt a hh

protected lemma Extensions.ContDiffOn.tx
    (hf : ContDiffOn ℝ m f s) (hg : ContDiffOn ℝ m g s) :
    ContDiffOn ℝ m (fun x => tx (f x) (g x)) s :=
  (txCLE n).contDiff.comp_contDiffOn (hf.prodMk hg)

protected lemma Extensions.ContDiffOn.sp (hh : ContDiffOn ℝ m h s) :
    ContDiffOn ℝ m (fun x => sp (h x)) s :=
  contDiff_sp.comp_contDiffOn hh

protected lemma Extensions.ContDiffWithinAt.tx
    (hf : ContDiffWithinAt ℝ m f s a) (hg : ContDiffWithinAt ℝ m g s a) :
    ContDiffWithinAt ℝ m (fun x => tx (f x) (g x)) s a :=
  (txCLE n).contDiff.comp_contDiffWithinAt (hf.prodMk hg)

protected lemma Extensions.ContDiffWithinAt.sp (hh : ContDiffWithinAt ℝ m h s a) :
    ContDiffWithinAt ℝ m (fun x => sp (h x)) s a :=
  contDiff_sp.comp_contDiffWithinAt hh

end

/-! ### Derivatives -/

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {f : (ι → ℝ) → ℝ} {g : (ι → ℝ) → Fin n → ℝ}
variable {h : (ι → ℝ) → Fin (n + 1) → ℝ}
variable {i : ι} {a : ι → ℝ} {s : Set (ι → ℝ)}

lemma pd_tx (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a) :
    pd i (fun x => tx (f x) (g x)) a = tx (pd i f a) (pd i g a) :=
  ((txCLE n).hasFDerivAt.comp a (hf.hasFDerivAt.prodMk hg.hasFDerivAt)).pd

lemma pdWithin_tx (hs : UniqueDiffWithinAt ℝ s a)
    (hf : DifferentiableWithinAt ℝ f s a) (hg : DifferentiableWithinAt ℝ g s a) :
    pdWithin s i (fun x => tx (f x) (g x)) a = tx (pdWithin s i f a) (pdWithin s i g a) :=
  ((txCLE n).hasFDerivAt.comp_hasFDerivWithinAt a
    (hf.hasFDerivWithinAt.prodMk hg.hasFDerivWithinAt)).pdWithin hs

lemma pd_sp_comp (hh : DifferentiableAt ℝ h a) :
    pd i (fun x => sp (h x)) a = sp (pd i h a) :=
  pd_clm_comp (spCLM n) hh

lemma pdWithin_sp_comp (hs : UniqueDiffWithinAt ℝ s a)
    (hh : DifferentiableWithinAt ℝ h s a) :
    pdWithin s i (fun x => sp (h x)) a = sp (pdWithin s i h a) :=
  pdWithin_clm_comp hs (spCLM n) hh

end

lemma pd_sp (z : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    pd i sp z = sp (Pi.single i 1) :=
  pd_clm (spCLM n)

section

variable {f : ℝ → ℝ} {g : ℝ → Fin n → ℝ} {h : ℝ → Fin (n + 1) → ℝ}
variable {f' : ℝ} {g' : Fin n → ℝ} {h' : Fin (n + 1) → ℝ} {a : ℝ} {s : Set ℝ}

protected lemma Extensions.HasDerivAt.tx (hf : HasDerivAt f f' a) (hg : HasDerivAt g g' a) :
    HasDerivAt (fun x => tx (f x) (g x)) (tx f' g') a :=
  (txCLE n).hasFDerivAt.comp_hasDerivAt a (hf.prodMk hg)

protected lemma Extensions.HasDerivWithinAt.tx
    (hf : HasDerivWithinAt f f' s a) (hg : HasDerivWithinAt g g' s a) :
    HasDerivWithinAt (fun x => tx (f x) (g x)) (tx f' g') s a :=
  (txCLE n).hasFDerivAt.comp_hasDerivWithinAt a (hf.prodMk hg)

protected lemma Extensions.HasDerivAt.sp (hh : HasDerivAt h h' a) :
    HasDerivAt (fun x => sp (h x)) (sp h') a :=
  (spCLM n).hasFDerivAt.comp_hasDerivAt a hh

protected lemma Extensions.HasDerivWithinAt.sp (hh : HasDerivWithinAt h h' s a) :
    HasDerivWithinAt (fun x => sp (h x)) (sp h') s a :=
  (spCLM n).hasFDerivAt.comp_hasDerivWithinAt a hh

end

/-! ### Partials as derivatives of restrictions -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : (Fin (n + 1) → ℝ) → F} {s : Set (Fin (n + 1) → ℝ)}
variable {t : ℝ} {x : Fin n → ℝ}

lemma hasDerivAt_tx_left' (t : ℝ) (x : Fin n → ℝ) :
    HasDerivAt (fun u => tx u x) (Pi.single 0 1) t := by
  rw [← tx_single_zero]
  exact (hasDerivAt_id t).tx (hasDerivAt_const t x)

/-- The time-coordinate partial gives the derivative at fixed spatial position. -/
lemma hasDerivAt_tx_left (hf : DifferentiableAt ℝ f (tx t x)) :
    HasDerivAt (fun u => f (tx u x)) (pd 0 f (tx t x)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_tx_left' t x)

lemma hasDerivWithinAt_tx_left {I : Set ℝ} (hf : DifferentiableWithinAt ℝ f s (tx t x))
    (hm : Set.MapsTo (fun u => tx u x) I s) :
    HasDerivWithinAt (fun u => f (tx u x)) (pdWithin s 0 f (tx t x)) I t :=
  hf.hasFDerivWithinAt.comp_hasDerivWithinAt t (hasDerivAt_tx_left' t x).hasDerivWithinAt hm

lemma pd_tx_right' (t : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    pd i (tx t) x = Pi.single i.succ 1 :=
  (pd_tx (differentiableAt_const t) differentiableAt_id).trans
    (by rw [pd_const, pd_id, tx_single_succ])

/-- Spatial partial computed at fixed time agrees with spacetime partial. -/
lemma pd_tx_right (hf : DifferentiableAt ℝ f (tx t x)) (i : Fin n) :
    pd i (fun y => f (tx t y)) x = pd i.succ f (tx t x) := by
  have h : DifferentiableAt ℝ (tx t) x := (differentiableAt_const t).tx differentiableAt_id
  exact (pd_comp hf h).trans (by rw [pd_tx_right', pd])

lemma pdWithin_tx_right {S : Set (Fin n → ℝ)} (hs : UniqueDiffWithinAt ℝ S x)
    (hf : DifferentiableWithinAt ℝ f s (tx t x))
    (hm : Set.MapsTo (tx t) S s) (i : Fin n) :
    pdWithin S i (fun y => f (tx t y)) x = pdWithin s i.succ f (tx t x) := by
  have h : DifferentiableAt ℝ (tx t) x := (differentiableAt_const t).tx differentiableAt_id
  exact (pdWithin_comp hs hf h.differentiableWithinAt hm).trans
    (by rw [pdWithin_eq_pd hs h, pd_tx_right', pdWithin])

open scoped Matrix

lemma jacmat_tx_mulVec (t : ℝ) (x v : Fin n → ℝ) :
    jacmat (tx t) x *ᵥ v = tx 0 v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, jacmat_apply, pd_tx_right', Pi.single_apply]
  cases i using Fin.cases <;> simp [Ne.symm (Fin.succ_ne_zero _)]

lemma transpose_jacmat_tx_mulVec (t : ℝ) (x : Fin n → ℝ) (z : Fin (n + 1) → ℝ) :
    (jacmat (tx t) x)ᵀ *ᵥ z = sp z := by
  ext i
  simp [Matrix.mulVec, dotProduct, jacmat_apply, pd_tx_right', Pi.single_apply, sp_apply]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
