module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Time
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Ordinary local calculus

Here `nice f x` means that `f` is smooth **near** `x`, not just at `x` (in the sense of
`ContDiffAt ℝ ∞`). This file proves the local calculus laws over ℝ (and ℂ-valued), except
for the optional `Factor` law.

For the vector and matrix bridges we use the elementwise norm, and
`sb_fix_matrix` locally; see there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open scoped Topology ContDiff FastInstances Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise
open Filter
sb_fix_matrix

variable {E : Type} {ι κ : Type} [Fintype ι] [Fintype κ]

instance : Streets ℝ where
  hood := 𝓝
  rt a := Real.sqrt |a|

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Smooth on a neighborhood of the given point. -/
def SmoothNear (f : X → E) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

instance : Spots ℝ E where
  nice := SmoothNear
  D i f x := fderiv ℝ f x (Pi.single i 1)

namespace SmoothNear

variable {f g : X → E} {x : X}

theorem contDiffAt (hf : SmoothNear f x) : ContDiffAt ℝ ∞ f x :=
  mem_of_mem_nhds hf

theorem differentiableAt (hf : SmoothNear f x) : DifferentiableAt ℝ f x :=
  hf.contDiffAt.differentiableAt (by simp)

theorem continuousAt (hf : SmoothNear f x) : ContinuousAt f x :=
  hf.contDiffAt.continuousAt

theorem of_contDiff (hf : ContDiff ℝ ∞ f) : SmoothNear f x :=
  Eventually.of_forall fun _ => hf.contDiffAt

theorem of_contDiffOn {s : Set X} (hf : ContDiffOn ℝ ∞ f s) (hs : s ∈ 𝓝 x) :
    SmoothNear f x :=
  (eventually_eventually_nhds.mpr hs).mono fun _ hy => hf.contDiffAt hy

theorem eventually (hf : SmoothNear f x) : ∀ᶠ y in 𝓝 x, SmoothNear f y :=
  eventually_eventually_nhds.mpr hf

theorem congr (hf : SmoothNear f x) (h : f =ᶠ[𝓝 x] g) :
    SmoothNear g x :=
  (Eventually.and hf (eventually_eventually_nhds.mpr h.symm)).mono fun _ hy =>
    hy.1.congr_of_eventuallyEq hy.2

theorem comp {f : Y → E} {g : X → Y}
    (hf : SmoothNear f (g x)) (hg : SmoothNear g x) :
    SmoothNear (fun y => f (g y)) x :=
  (Eventually.and hg (hg.continuousAt.eventually hf)).mono fun _ hy =>
    hy.2.comp _ hy.1

theorem fderiv_right (hf : SmoothNear f x) : SmoothNear (fderiv ℝ f) x :=
  Eventually.mono hf fun _ hy => hy.fderiv_right (by simp)

theorem pi {f : X → ι → E} :
    SmoothNear f x ↔ ∀ i, SmoothNear (fun y => f y i) x := by
  simp only [SmoothNear, contDiffAt_pi, eventually_all]

theorem matrix {f : X → Matrix ι κ E} :
    SmoothNear f x ↔ ∀ i j, SmoothNear (fun y => f y i j) x :=
  (pi (f := fun y i j => f y i j)).trans (forall_congr' fun _ => pi)

theorem fderiv_pi {f : X → ι → E} (hf : SmoothNear f x) (v : X) (i : ι) :
    fderiv ℝ f x v i = fderiv ℝ (fun y => f y i) x v := by
  rw [fderiv_apply hf.differentiableAt]
  rfl

theorem fderiv_matrix {f : X → Matrix ι κ E} (hf : SmoothNear f x)
    (v : X) (i : ι) (j : κ) :
    fderiv ℝ f x v i j = fderiv ℝ (fun y => f y i j) x v := by
  have h : SmoothNear (fun y i j => f y i j) x := hf
  exact (congrFun (h.fderiv_pi v i) j).trans ((pi.mp h i).fderiv_pi v j)

theorem fderiv_pair (hf : SmoothNear f x) (v w : X) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = fderiv ℝ (fderiv ℝ f) x v w := by
  rw [fderiv_clm_apply hf.fderiv_right.differentiableAt (differentiableAt_const w)]
  simp

end SmoothNear

variable [DecidableEq ι] {x : ι → ℝ} {f : (ι → ℝ) → E}

theorem hood_real (x : ι → ℝ) : hood x = 𝓝 x := rfl

theorem Spots.nice.smoothNear (hf : nice f x) : SmoothNear f x := hf

theorem nice_real :
    nice f x ↔ SmoothNear f x := Iff.rfl

theorem D_real (i : ι) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    D i f x = fderiv ℝ f x (Pi.single i 1) := rfl

theorem fderiv_eq_sum_D (f : (ι → ℝ) → E) (x v : ι → ℝ) :
    fderiv ℝ f x v = ∑ i, v i • D i f x := by
  simp only [D_real, ← map_smul, ← map_sum]
  congr 1
  funext i
  simp [Pi.single_apply]

theorem real_D_comm (hf : nice f x) (i j : ι) :
    D i (D j f) x = D j (D i f) x := by
  change fderiv ℝ (fun y => fderiv ℝ f y _) x _ = fderiv ℝ (fun y => fderiv ℝ f y _) x _
  rw [hf.smoothNear.fderiv_pair, hf.smoothNear.fderiv_pair]
  exact hf.smoothNear.contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem niceV_real {f : (ι → ℝ) → κ → E} :
    niceV f x ↔ SmoothNear f x :=
  SmoothNear.pi.symm

variable {α : Type} [Fintype α]

theorem niceM_real {f : (ι → ℝ) → Matrix κ α E} :
    niceM f x ↔ SmoothNear f x :=
  SmoothNear.matrix.symm

theorem niceV.fderiv_D {f : (ι → ℝ) → κ → E} (hf : niceV f x) (i : ι) (j : κ) :
    fderiv ℝ f x (Pi.single i 1) j = D i (fun y => f y j) x :=
  (niceV_real.mp hf).fderiv_pi _ _

theorem niceM.fderiv_D {f : (ι → ℝ) → Matrix κ α E} (hf : niceM f x)
    (i : ι) (j : κ) (k : α) :
    fderiv ℝ f x (Pi.single i 1) j k = D i (fun y => f y j k) x :=
  (niceM_real.mp hf).fderiv_matrix _ _ _

theorem real_D_comp [DecidableEq κ] {f : (κ → ℝ) → E} {g : (ι → ℝ) → κ → ℝ}
    (hf : nice f (g x)) (hg : niceV g x) (i : ι) :
    D i (fun y => f (g y)) x = ∑ j, D i (fun y => g y j) x • D j f (g x) := by
  rw [D_real, fderiv_fun_comp x hf.smoothNear.differentiableAt
    (niceV_real.mp hg).differentiableAt, ContinuousLinearMap.comp_apply,
    fderiv_eq_sum_D]
  simp only [hg.fderiv_D]

end Normed

instance : City ℝ where
  hood_self h := mem_of_mem_nhds h
  hood_hood h := eventually_eventually_nhds.mpr h
  nice_proj i := SmoothNear.of_contDiff (contDiff_apply ℝ ℝ i)
  D_proj i j := by
    rw [D_real]
    change fderiv ℝ (ContinuousLinearMap.proj j : (_ → ℝ) →L[ℝ] ℝ) _ _ = _
    rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply]
    simp only [eq_comm]
  tendsto_hood hf := (niceV_real.mp hf).continuousAt
  eventually_pos hf h := hf.smoothNear.continuousAt.eventually (lt_mem_nhds h)
  rt_nonneg _ := Real.sqrt_nonneg _
  rt_sq a := Real.sq_sqrt (abs_nonneg a)
  nice_rt hf h :=
    (Eventually.and hf.smoothNear (hf.smoothNear.continuousAt.eventually_ne h)).mono
      fun _ hy => (hy.1.abs hy.2).sqrt (abs_ne_zero.mpr hy.2)

theorem laws_real [NormedField E] [NormedAlgebra ℝ E] : Laws ℝ E where
  congr hf h := hf.smoothNear.congr h
  D_congr _ h i := by
    rw [hood_real] at h
    rw [D_real, D_real, h.fderiv_eq]
  eventually hf := hf.smoothNear.eventually
  eventually_ne hf h := hf.smoothNear.continuousAt.eventually_ne h
  nice_const _ := SmoothNear.of_contDiff contDiff_const
  D_const i a := by rw [D_real, fderiv_fun_const]; rfl
  add hf hg :=
    (Eventually.and hf.smoothNear hg.smoothNear).mono fun _ h => h.1.add h.2
  mul hf hg :=
    (Eventually.and hf.smoothNear hg.smoothNear).mono fun _ h => h.1.mul h.2
  D_add hf hg i := by
    rw [D_real, fderiv_fun_add hf.smoothNear.differentiableAt hg.smoothNear.differentiableAt]
    rfl
  D_mul hf hg i := by
    rw [D_real, D_real, D_real,
      fderiv_fun_mul hf.smoothNear.differentiableAt hg.smoothNear.differentiableAt,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, add_comm, mul_comm]
  inv hf h :=
    (Eventually.and hf.smoothNear (hf.smoothNear.continuousAt.eventually_ne h)).mono
      fun _ hy => hy.1.inv hy.2
  diff hf i :=
    Eventually.mono hf.smoothNear.fderiv_right fun _ hy => hy.clm_apply contDiffAt_const
  D_comm hf i j := real_D_comm hf i j
  comp hf hg := hf.smoothNear.comp (niceV_real.mp hg)
  D_comp hf hg i := real_D_comp hf hg i
  nice_map hf := by
    simp only [Algebra.algebraMap_eq_smul_one]
    exact Eventually.mono hf.smoothNear fun _ hy => hy.smul contDiffAt_const
  D_map hf i := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [D_real, fderiv_smul_const hf.smoothNear.differentiableAt]
    rfl

instance : Laws ℝ ℝ := laws_real

instance : Laws ℝ ℂ := laws_real

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t : ℝ} {x : ι → ℝ} {α : Type} [Fintype α]

theorem SmoothNear.comp_equiv
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃L[ℝ] Y) (f : Y → E) (x : X) :
    SmoothNear (fun y => f (e y)) x ↔ SmoothNear f (e x) := by
  constructor
  · intro h
    have h' : SmoothNear (fun y => f (e y)) (e.symm (e x)) := by
      rwa [e.symm_apply_apply]
    simpa only [e.apply_symm_apply] using h'.comp (of_contDiff e.symm.contDiff)
  · intro h
    exact h.comp (of_contDiff e.contDiff)

theorem hoodAt_real (t : ℝ) : hoodAt t = 𝓝 t :=
  (ContinuousLinearEquiv.funUnique Unit ℝ ℝ).map_nhds_eq (fun _ => t)

theorem niceAt_real {f : ℝ → E} :
    niceAt f t ↔ SmoothNear f t :=
  SmoothNear.comp_equiv (ContinuousLinearEquiv.funUnique Unit ℝ ℝ) f (fun _ => t)

theorem dot_real (f : ℝ → E) :
    dot f = deriv f := by
  funext t
  let e := ContinuousLinearEquiv.funUnique Unit ℝ ℝ
  change fderiv ℝ (f ∘ e) (fun _ => t) (Pi.single () 1) = _
  rw [e.comp_right_fderiv]
  rfl

theorem niceAtV_real {f : ℝ → κ → E} :
    niceAtV f t ↔ SmoothNear f t := by
  rw [SmoothNear.pi]
  exact forall_congr' fun _ => niceAt_real

theorem niceAtM_real {f : ℝ → Matrix κ α E} :
    niceAtM f t ↔ SmoothNear f t := by
  rw [SmoothNear.matrix]
  exact forall_congr' fun _ => forall_congr' fun _ => niceAt_real

theorem dotV_real {f : ℝ → κ → E} (hf : niceAtV f t) :
    dotV f t = deriv f t := by
  funext i
  rw [dotV, dot_real]
  exact ((niceAtV_real.mp hf).fderiv_pi _ i).symm

theorem dotM_real {f : ℝ → Matrix κ α E} (hf : niceAtM f t) :
    dotM f t = deriv f t := by
  ext i j
  rw [dotM, Matrix.of_apply, dot_real]
  exact ((niceAtM_real.mp hf).fderiv_matrix _ i j).symm

private def optionEquiv :
    (Option ι → ℝ) ≃L[ℝ] ℝ × (ι → ℝ) :=
  (LinearEquiv.piOptionEquivProd ℝ (M := fun _ => ℝ)).toContinuousLinearEquiv

variable [DecidableEq ι]

theorem hoodJoint_real (t : ℝ) (x : ι → ℝ) : hoodJoint t x = 𝓝 (t, x) :=
  optionEquiv.map_nhds_eq (stamp t x)

theorem niceJoint_real {f : ℝ → (ι → ℝ) → E} :
    niceJoint f t x ↔ SmoothNear (Function.uncurry f) (t, x) :=
  SmoothNear.comp_equiv (optionEquiv (ι := ι)) (Function.uncurry f) (stamp t x)

theorem niceJointV_real {f : ℝ → (ι → ℝ) → κ → E} :
    niceJointV f t x ↔ SmoothNear (Function.uncurry f) (t, x) := by
  rw [SmoothNear.pi]
  exact forall_congr' fun _ => niceJoint_real

theorem niceJointM_real {f : ℝ → (ι → ℝ) → Matrix κ α E} :
    niceJointM f t x ↔ SmoothNear (Function.uncurry f) (t, x) := by
  rw [SmoothNear.matrix]
  exact forall_congr' fun _ => forall_congr' fun _ => niceJoint_real

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal
