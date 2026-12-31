module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcAxes
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Partial derivative calculus

We often prefer rules about `pd` and `pds` (derivatives still valued
in the original space) to carrying around (multi)linear maps or
`HasFDerivAt` statements. We use these at points with sufficient
ambient smoothness; hypotheses `CAt` play nicely with iteration,
automation and convergence. See also `Calc.Higher` and `Calc.PDiff`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι κ : Type} {k l : ℕ∞} {n : ℕ} {x : E} {f g : E → F}

namespace CAt

theorem lower (h : CAt k f x) (hl : l ≤ k) : CAt l f x :=
  h.of_le (WithTop.coe_le_coe.mpr hl)

theorem of_nat (h : ∀ n : ℕ, n ≤ k → CAt n f x) : CAt k f x := by
  cases k with
  | top => exact contDiffAt_infty.mpr fun n => h n le_top
  | coe n => exact h n le_rfl

theorem diff (h : CAt k f x) (hk : 1 ≤ k) : DifferentiableAt ℝ f x :=
  (h.lower hk).differentiableAt (by simp)

theorem diff1 (h : CAt 1 f x) : DifferentiableAt ℝ f x :=
  h.diff le_rfl

theorem congr (h : CAt k f x) (he : g =ᶠ[𝓝 x] f) : CAt k g x :=
  h.congr_of_eventuallyEq he

theorem ev (h : CAt k f x) (hk : k ≠ ⊤) : ∀ᶠ y in 𝓝 x, CAt k f y :=
  h.eventually (by simpa)

theorem ev_nat (h : CAt n f x) : ∀ᶠ y in 𝓝 x, CAt n f y :=
  h.ev (by simp)

theorem chain {g : F → G} (hg : CAt k g (f x)) (hf : CAt k f x) :
    CAt k (fun y => g (f y)) x :=
  hg.comp x hf

theorem const (c : F) : CAt k (fun _ => c) x := contDiffAt_const

theorem pi_iff [Fintype ι] {f : E → ι → F} :
    CAt k f x ↔ ∀ i, CAt k (fun y => f y i) x :=
  contDiffAt_pi

theorem clm (h : CAt k f x) (A : F →L[ℝ] G) : CAt k (fun y => A (f y)) x :=
  (const A).clm_apply h

theorem fderiv_c (h : CAt k f x) (hl : l + 1 ≤ k) : CAt l (fderiv ℝ f) x :=
  h.fderiv_right (by exact_mod_cast hl)

theorem pd [Axes E ι] (h : CAt k f x) (i : ι) (hl : l + 1 ≤ k) :
    CAt l (pd i f) x :=
  (h.fderiv_c hl).clm_apply (const (axis E i))

theorem pds [Axes E ι] (h : CAt k f x) (w : List ι) (hl : l + w.length ≤ k) :
    CAt l (pds w f) x := by
  induction w generalizing l with
  | nil => exact h.lower (by simpa using hl)
  | cons i w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl
    rw [add_comm _ 1, ← add_assoc] at hl
    exact (ih hl).pd i le_rfl

end CAt

namespace COn

variable {s : Set E}

theorem lower (h : COn k f s) (hl : l ≤ k) : COn l f s :=
  fun _ hx => (h _ hx).lower hl

theorem pd [Axes E ι] (h : COn k f s) (i : ι) (hl : l + 1 ≤ k) :
    COn l (pd i f) s :=
  fun _ hx => (h _ hx).pd i hl

theorem pds [Axes E ι] (h : COn k f s) (w : List ι) (hl : l + w.length ≤ k) :
    COn l (pds w f) s :=
  fun _ hx => (h _ hx).pds w hl

theorem continuousOn (h : COn k f s) : ContinuousOn f s :=
  fun _ hx => (h _ hx).continuousAt.continuousWithinAt

end COn

variable [Axes E ι] (i : ι)

theorem pd_of {L : E →L[ℝ] F} (h : HasFDerivAt f L x) :
    pd i f x = L (axis E i) := by
  rw [pd, h.fderiv]

theorem pd_congr (h : f =ᶠ[𝓝 x] g) : pd i f x = pd i g x := by
  rw [pd, pd, h.fderiv_eq]

theorem pd_congr_ev (h : f =ᶠ[𝓝 x] g) : pd i f =ᶠ[𝓝 x] pd i g :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ hy => congrArg (fun l : E →L[ℝ] F => l (axis E i)) hy

@[simp] theorem pd_const (c : F) : pd i (fun _ => c) x = 0 :=
  pd_of i (hasFDerivAt_const _ _)

theorem pd_id : pd i (fun y => y) x = axis E i :=
  pd_of i (hasFDerivAt_id _)

theorem pd_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y + g y) x = pd i f x + pd i g x :=
  pd_of i (hf.hasFDerivAt.add hg.hasFDerivAt)

theorem pd_neg : pd i (fun y => -f y) x = -pd i f x := by
  simp [pd]

theorem pd_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y - g y) x = pd i f x - pd i g x :=
  pd_of i (hf.hasFDerivAt.sub hg.hasFDerivAt)

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]

theorem pd_mul {f g : E → A} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x :=
  (pd_of i (hf.hasFDerivAt.mul' hg.hasFDerivAt)).trans (add_comm (f x * _) _)

theorem pd_smul [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    {a : E → A} (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => a y • f y) x = pd i a x • f x + a x • pd i f x := by
  rw [add_comm]
  exact pd_of i (ha.hasFDerivAt.smul hf.hasFDerivAt)

theorem pd_sum {s : Finset κ} {f : κ → E → F}
    (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) x) :
    pd i (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, pd i (f j) x := by
  rw [pd_of i (HasFDerivAt.fun_sum fun j hj => (hf j hj).hasFDerivAt),
    sum_apply]
  rfl

theorem pd_clm (A : F →L[ℝ] G) (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => A (f y)) x = A (pd i f x) :=
  pd_of i (A.hasFDerivAt.comp x hf.hasFDerivAt)

theorem pd_eval {A : E → F →L[ℝ] G} (hA : DifferentiableAt ℝ A x)
    (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => A y (f y)) x = pd i A x (f x) + A x (pd i f x) := by
  rw [add_comm]
  exact pd_of i (hA.hasFDerivAt.clm_apply hf.hasFDerivAt)

theorem pd_prod {g : E → G} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => (f y, g y)) x = (pd i f x, pd i g x) :=
  pd_of i (hf.hasFDerivAt.prodMk hg.hasFDerivAt)

theorem pd_apply [Fintype κ] {f : E → κ → F} (hf : DifferentiableAt ℝ f x) (j : κ) :
    pd i (fun y => f y j) x = pd i f x j :=
  pd_clm i (.proj j) hf

theorem pd_pi [Fintype κ] {f : κ → E → F} (hf : ∀ j, DifferentiableAt ℝ (f j) x) :
    pd i (fun y j => f j y) x = fun j => pd i (f j) x :=
  pd_of i (hasFDerivAt_pi.mpr fun j => (hf j).hasFDerivAt)

theorem pd_chain {g : F → G} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => g (f y)) x = fderiv ℝ g (f x) (pd i f x) :=
  pd_of i (hg.hasFDerivAt.comp x hf.hasFDerivAt)

theorem fderiv_eq_sum [Fintype ι] (f : E → F) (x v : E) :
    fderiv ℝ f x v = ∑ i : ι, Axes.coord i v • pd i f x := by
  conv_lhs => rw [← Axes.expansion v, map_sum]
  simp_rw [map_smul, pd]

theorem pd_comp [Fintype κ] [Axes F κ] {g : F → G} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => g (f y)) x = ∑ j : κ, Axes.coord j (pd i f x) • pd j g (f x) :=
  (pd_chain i hg hf).trans (fderiv_eq_sum ..)

theorem pd_scalar {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {g : 𝕜 → 𝕜} {d : 𝕜} {a : E → 𝕜}
    (hg : HasDerivAt g d (a x)) (ha : DifferentiableAt ℝ a x) :
    pd i (fun y => g (a y)) x = d * pd i a x :=
  pd_of i (hg.comp_hasFDerivAt x ha.hasFDerivAt)

theorem pd_real (f : ℝ → F) (x : ℝ) : pd () f x = deriv f x := rfl

theorem pd_inl [Axes F κ] {g : E × F → G} {y : F} (hg : DifferentiableAt ℝ g (x, y)) :
    pd (.inl i : ι ⊕ κ) g (x, y) = pd i (fun z => g (z, y)) x :=
  (pd_of i (hg.hasFDerivAt.comp x ((hasFDerivAt_id _).prodMk (hasFDerivAt_const y x)))).symm

theorem pd_inr [Axes F κ] {g : F × E → G} {y : F} (hg : DifferentiableAt ℝ g (y, x)) :
    pd (.inr i : κ ⊕ ι) g (y, x) = pd i (fun z => g (y, z)) x :=
  (pd_of i (hg.hasFDerivAt.comp x ((hasFDerivAt_const y x).prodMk (hasFDerivAt_id _)))).symm

@[simp] theorem pds_nil (f : E → F) : pds [] f = f := rfl

theorem pds_cons (w : List ι) (f : E → F) : pds (i :: w) f = pd i (pds w f) := rfl

theorem pds_append (w v : List ι) (f : E → F) :
    pds (w ++ v) f = pds w (pds v f) := by
  simp [pds]

theorem pds_congr_ev (w : List ι) (h : f =ᶠ[𝓝 x] g) :
    pds w f =ᶠ[𝓝 x] pds w g := by
  induction w with
  | nil => exact h
  | cons i w ih => exact pd_congr_ev i ih

theorem pds_congr (w : List ι) (h : f =ᶠ[𝓝 x] g) :
    pds w f x = pds w g x :=
  (pds_congr_ev w h).eq_of_nhds

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
