module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Linear algebra and scaled estimates for the adjoint lemma

This directory implements the positive-commutator argument of Mh–Mi.

* Complexified fibers `CV` and matrices `CM`.
* Jets at one or two scales.
* Second-order differential operators; exact left composition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Adj

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow

section
open scoped TensorRing.Gen

open Ultra _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff RealInnerProductSpace
open scoped FastInstances FastInstances.Normed

section Fibers

open Complex (I)
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

abbrev RV := Fin 10 → ℝ
abbrev RM := Matrix (Fin 10) (Fin 10) ℝ

/-- Complexified tensor components, with Euclidean norm. -/
def CV := EuclideanSpace ℂ (Fin 10)
deriving NormedAddCommGroup, InnerProductSpace ℂ

instance : InnerProductSpace ℝ CV := .rclikeToReal ℂ _

instance : FiniteDimensional ℂ CV :=
  (show Module.Finite ℂ (EuclideanSpace ℂ (Fin 10)) from inferInstance)

instance : FiniteDimensional ℝ CV := FiniteDimensional.trans ℝ ℂ CV
instance : CompleteSpace CV := FiniteDimensional.complete ℂ CV

/-- Endomorphisms of the complexified fiber. Like CV, a synonym
to limit unification and typeclass inference costs. -/
def CM := CV →L[ℂ] CV
deriving NormedRing, NormedAlgebra ℂ

instance : StarRing CM := show StarRing (CV →L[ℂ] CV) from inferInstance
instance : NormedStarGroup CM := show NormedStarGroup (CV →L[ℂ] CV) from inferInstance
instance : StarModule ℂ CM := show StarModule ℂ (CV →L[ℂ] CV) from inferInstance

instance : FiniteDimensional ℂ CM := show FiniteDimensional ℂ (CV →L[ℂ] CV) from inferInstance
instance : FiniteDimensional ℝ CM := FiniteDimensional.trans ℝ ℂ CM
instance : CompleteSpace CM := FiniteDimensional.complete ℂ CM

abbrev X4 := Fin 4 → ℝ
abbrev Phase := X4 × X4

/-! ### Optional instance shortcuts

Use `open scoped Speed` with the same instances as here (elementwise
matrix norms and FastInstances). These cache some of the expensive
searches on CM etc. -/

local macro "cacheE " E:term : command =>
  `(
  @[reducible] scoped instance (priority := 1010) : NormedAddCommGroup $E := inferInstance
  @[reducible] scoped instance (priority := 1010) : NormedSpace ℝ $E := inferInstance
  @[reducible] scoped instance (priority := 1010) : AddCommMonoid $E := inferInstance
  @[reducible] scoped instance (priority := 1010) : Module ℝ $E := inferInstance
  @[reducible] scoped instance (priority := 1010) : TopologicalSpace $E := inferInstance
  )

local macro "cacheC " E:term : command =>
  `(
  @[reducible] scoped instance (priority := 1010) : NormedSpace ℂ $E := inferInstance
  @[reducible] scoped instance (priority := 1010) : Module ℂ $E := inferInstance
  )

namespace Speed

cacheE X4
cacheE Phase
cacheE RV
cacheE RM
cacheE CV
cacheC CV
cacheE CM
cacheC CM
@[reducible] scoped instance (priority := 1010) : NormedAlgebra ℝ CM := inferInstance

end Speed

open scoped Speed

namespace CM

def lin (A : CM) : CV →L[ℂ] CV := A

def apply (A : CM) (x : CV) : CV := A.lin x

instance : CoeFun CM (fun _ => CV → CV) := ⟨apply⟩

variable (A B : CM) (x y : CV)

@[ext]
theorem ext {A B : CM} (h : ∀ x, A x = B x) : A = B :=
  show A.lin = B.lin from ContinuousLinearMap.ext h

@[simp] theorem lin_apply : A.lin x = A x := rfl
theorem norm_apply : ‖A x‖ ≤ ‖A‖ * ‖x‖ := A.lin.le_opNorm _

@[simp] theorem zero_apply : (0 : CM) x = 0 := rfl
@[simp] theorem one_apply : (1 : CM) x = x := rfl
@[simp] theorem add_apply : (A + B) x = A x + B x := rfl
@[simp] theorem sub_apply : (A - B) x = A x - B x := rfl
@[simp] theorem neg_apply : (-A) x = -A x := rfl
@[simp] theorem mul_apply : (A * B) x = A (B x) := rfl
@[simp] theorem smul_apply (r : ℝ) : (r • A) x = r • A x := rfl
@[simp] theorem csmul_apply (r : ℂ) : (r • A) x = r • A x := rfl

@[simp] theorem apply_zero : A 0 = 0 := map_zero A.lin
@[simp] theorem apply_add : A (x + y) = A x + A y := map_add A.lin x y
@[simp] theorem apply_sub : A (x - y) = A x - A y := map_sub A.lin x y
@[simp] theorem apply_neg : A (-x) = -A x := map_neg A.lin x
@[simp] theorem apply_csmul (r : ℂ) : A (r • x) = r • A x := map_smul A.lin r x
@[simp] theorem apply_smul (r : ℝ) : A (r • x) = r • A x := by
  simpa using A.apply_csmul x r

theorem apply_sum {ι : Type} (s : Finset ι) (u : ι → CV) :
    A (∑ i ∈ s, u i) = ∑ i ∈ s, A (u i) := map_sum A.lin u s

end CM

def coords : CV ≃ₗ[ℂ] (Fin 10 → ℂ) :=
  WithLp.linearEquiv 2 ℂ _

def re : CV →L[ℝ] RV :=
  LinearMap.toContinuousLinearMap
    { toFun x i := (coords x i).re
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; rw [← Complex.coe_smul, map_smul]; simp }

def im : CV →L[ℝ] RV :=
  LinearMap.toContinuousLinearMap
    { toFun x i := (coords x i).im
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; rw [← Complex.coe_smul, map_smul]; simp }

def inc : RV →L[ℝ] CV :=
  LinearMap.toContinuousLinearMap
    { toFun x := coords.symm fun i => (x i : ℂ)
      map_add' := by intros; rw [← map_add]; congr; ext; simp
      map_smul' := by intros; rw [← Complex.coe_smul _ (coords.symm _), ← map_smul]; congr; ext; simp }

@[simp] theorem re_inc (x : RV) : re (inc x) = x := rfl
@[simp] theorem im_inc (x : RV) : im (inc x) = 0 := rfl

theorem cv_ext {x y : CV} (hr : re x = re y) (hi : im x = im y) : x = y :=
  coords.injective (funext fun i => Complex.ext (congrFun hr i) (congrFun hi i))

theorem re_smul (a : ℂ) (x : CV) : re (a • x) = a.re • re x - a.im • im x :=
  funext fun i => Complex.mul_re _ (coords x i)
theorem im_smul (a : ℂ) (x : CV) : im (a • x) = a.re • im x + a.im • re x :=
  funext fun i => Complex.mul_im _ (coords x i)

@[simp] theorem re_I (x : CV) : re (I • x) = -im x := by simp [re_smul]
@[simp] theorem im_I (x : CV) : im (I • x) = re x := by simp [im_smul]

theorem inc_re_im (x : CV) : inc (re x) + I • inc (im x) = x := by
  apply cv_ext <;> simp

theorem cv_inner (x y : CV) : ⟪x, y⟫ = re x ⬝ᵥ re y + im x ⬝ᵥ im y := by
  rw [dotProduct_comm (re x), dotProduct_comm (im x)]
  change (∑ i, coords y i * (starRingEnd ℂ) (coords x i)).re = _
  simp only [Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add, Finset.sum_add_distrib]
  rfl

@[simp] theorem inner_inc_left (x : RV) (y : CV) : ⟪inc x, y⟫ = x ⬝ᵥ re y := by
  simp [cv_inner]

@[simp] theorem inner_inc_right (x : CV) (y : RV) : ⟪x, inc y⟫ = re x ⬝ᵥ y := by
  simp [cv_inner]

def runRM (A : RM) (x : CV) : CV :=
  inc (A *ᵥ re x) + I • inc (A *ᵥ im x)

private theorem re_run (A : RM) (x : CV) : re (runRM A x) = A *ᵥ re x := by simp [runRM]
private theorem im_run (A : RM) (x : CV) : im (runRM A x) = A *ᵥ im x := by simp [runRM]

def runMap (A : RM) : CM :=
  LinearMap.toContinuousLinearMap
    { toFun := runRM A
      map_add' := by
        intros; apply cv_ext <;> simp [re_run, im_run, Matrix.mulVec_add]
      map_smul' := by
        intros; apply cv_ext <;>
          simp [re_run, im_run, re_smul, im_smul, Matrix.mulVec_add,
            Matrix.mulVec_sub, Matrix.mulVec_smul] }

/-- Complexification. -/
def cx : RM →L[ℝ] CM :=
  LinearMap.toContinuousLinearMap
    { toFun := runMap
      map_add' := by
        intro A B
        ext x
        change runRM _ x = runRM _ _ + runRM _ _
        apply cv_ext <;> simp [re_run, im_run, Matrix.add_mulVec]
      map_smul' := by
        intro a A
        ext x
        change runRM _ x = a • runRM _ _
        apply cv_ext <;> simp [re_run, im_run, Matrix.smul_mulVec] }

@[simp] theorem re_cx (A : RM) (x : CV) : re (cx A x) = A *ᵥ re x := re_run ..
@[simp] theorem im_cx (A : RM) (x : CV) : im (cx A x) = A *ᵥ im x := im_run ..

@[simp] theorem cx_inc (A : RM) (x : RV) : cx A (inc x) = inc (A *ᵥ x) := by
  apply cv_ext <;> simp

@[simp] theorem cx_mul (A B : RM) : cx (A*B) = cx A * cx B := by
  ext x; apply cv_ext <;> simp

@[simp] theorem cx_one : cx 1 = 1 := by ext; apply cv_ext <;> simp

theorem star_left (A : CM) (x y : CV) : ⟪star A x, y⟫ = ⟪x, A y⟫ :=
  congrArg Complex.re (A.lin.adjoint_inner_left y x)

theorem star_right (A : CM) (x y : CV) : ⟪x, star A y⟫ = ⟪A x, y⟫ := by
  rw [real_inner_comm, star_left, real_inner_comm]

theorem star_cx (A : RM) : star (cx A) = cx Aᵀ := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [star_left]
  simp [cv_inner, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

def act : CM →L[ℝ] CV →L[ℝ] CV :=
  ContinuousLinearMap.restrictScalarsL ℂ CV CV ℝ ℝ

@[simp] theorem act_apply (A : CM) (x : CV) : act A x = A x := rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : WithTop ℕ∞} {f : E → CM} {g : E → CV} {x : E}

theorem Extensions.ContDiffAt.cm (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => f y (g y)) x :=
  (act.contDiff.comp_contDiffAt _ hf).clm_apply hg

theorem Extensions.ContDiff.cm (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun y => f y (g y)) :=
  (act.contDiff.comp hf).clm_apply hg

end Fibers

open scoped Speed

theorem pd_cm {f : X4 → CM} {g : X4 → CV} {x : X4} {i : Fin 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y (g y)) x = pd i f x (g x) + f x (pd i g x) :=
  pd_bilinear (i := i) act hf hg

theorem pd_csmul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {f : X4 → ℂ} {g : X4 → E} {x : X4} {i : Fin 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y • g y) x = pd i f x • g x + f x • pd i g x :=
  pd_bilinear (i := i) (ContinuousLinearMap.lsmul ℝ ℂ) hf hg

/-! ## Scaled jets -/

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def sc (δ : ℝ) : E ≃L[ℝ] E :=
  if h : δ ≠ 0 then Units.mk0 δ h • ContinuousLinearEquiv.refl ℝ E
  else .refl ℝ E

theorem sc_apply {δ : ℝ} (h : δ ≠ 0) (x : E) : sc δ x = δ • x := by
  rw [sc, dite_eq_left h]; rfl

theorem sc_symm_apply {δ : ℝ} (h : δ ≠ 0) (x : E) : (sc δ).symm x = δ⁻¹ • x := by
  apply (sc δ).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, sc_apply h, smul_inv_smul₀ h]

/-- Jet bounds at a specified scale. -/
def SJ (b : Budget) (n : ℕ) (S : Hy (E ≃L[ℝ] E)) (x : Hy E) (A : Hy ℝ)
    (f : Hy (E → F)) : Prop :=
  JetAt b n A (fun y => f (x + S y)) 0

variable {b : Budget} {n : ℕ} {S : Hy (E ≃L[ℝ] E)} {x : Hy E}
  {A B : Hy ℝ} {f g : Hy (E → F)}

namespace SJ

theorem jet (h : SJ b n S x A f) : JetAt b n A (fun y => f (x + S y)) 0 := h

theorem val (h : SJ b n S x A f) : ‖f x‖ ≲[b] A := by
  simpa only [map_zero, add_zero] using h.jet.val

theorem cd (h : SJ b n S x A f) : Ev (ContDiffAt ℝ n f x) := by
  filter_upwards [h.jet.cd] with i hi
  have h₂ : ContDiffAt ℝ n (fun z => S.symm (z - x)) x :=
    S.symm.contDiff.comp_contDiffAt x (contDiffAt_id.sub contDiffAt_const)
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
    using ContDiffAt.comp (g := fun y => f (x + S y)) x (by simpa using hi) h₂

theorem congr (h : SJ b n S x A f) (he : Ev (g =ᶠ[𝓝 x] f)) : SJ b n S x A g := by
  refine h.jet.congr ?_
  filter_upwards [he] with i hi
  apply hi.comp_tendsto
  simpa using! ((continuous_const (y := x)).add S.continuous).tendsto (0 : E)

theorem mono (h : SJ b n S x A f) (hl : A ≲[b] B) : SJ b n S x B f :=
  h.jet.mono hl

theorem mono_budget {c : Budget} (h : SJ b n S x A f) (hl : b ≤ c) : SJ c n S x A f :=
  h.jet.mono_budget hl

theorem lower {m : ℕ} (h : SJ b n S x A f) (hl : m ≤ n := by decide) : SJ b m S x A f :=
  h.jet.of_le (.of_forall hl)

theorem const {z : Hy F} (h : ‖z‖ ≲[b] A) : SJ b n S x A (fun _ => z) :=
  JetAt.const h

theorem zero : SJ b n S x A (fun _ => (0 : F)) := JetAt.zero

theorem neg (h : SJ b n S x A f) : SJ b n S x A (fun y => -f y) := h.jet.neg

theorem add (h : SJ b n S x A f) (j : SJ b n S x A g) :
    SJ b n S x A (fun y => f y + g y) :=
  h.jet.add j.jet

theorem sub (h : SJ b n S x A f) (j : SJ b n S x A g) :
    SJ b n S x A (fun y => f y - g y) :=
  h.jet.sub j.jet

theorem sum {ι : Type} {s : Finset ι} {f : Hy (ι → E → F)}
    (h : ∀ i ∈ s, SJ b n S x A (f i)) :
    SJ b n S x A (fun y => ∑ i ∈ s, f i y) :=
  JetAt.sum (f := fun i y => f i (x + S y)) h

theorem prod {g : Hy (E → G)} (h : SJ b n S x A f) (j : SJ b n S x A g) :
    SJ b n S x A (fun y => (f y, g y)) :=
  h.jet.prodMk j.jet

theorem map (h : SJ b n S x A f) (L : F →L[ℝ] G) :
    SJ b n S x A (fun y => L (f y)) :=
  h.jet.map L

theorem bilin {g : Hy (E → G)} (h : SJ b n S x A f) (L : F →L[ℝ] G →L[ℝ] H)
    (j : SJ b n S x B g) :
    SJ b n S x (A * B) (fun y => L (f y) (g y)) :=
  h.jet.bilinear L j.jet (.const _)

theorem mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (E → R)}
    (h : SJ b n S x A f) (j : SJ b n S x B g) :
    SJ b n S x (A * B) (fun y => f y * g y) :=
  h.jet.mul j.jet (.const _)

theorem smul {f : Hy (E → ℝ)} (h : SJ b n S x A f) (j : SJ b n S x B g) :
    SJ b n S x (A * B) (fun y => f y • g y) :=
  h.jet.smul j.jet (.const _)

theorem csmul [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] {f : Hy (E → ℂ)}
    (h : SJ b n S x A f) (j : SJ b n S x B g) :
    SJ b n S x (A * B) (fun y => f y • g y) :=
  h.bilin (.lsmul ℝ ℂ) j

theorem const_smul {c : Hy ℝ} (h : SJ b n S x A f) (hc : c ≲[b] B) :
    SJ b n S x (B * A) (fun y => c • f y) :=
  h.jet.const_smul hc

/-- Compose with a unit-scale outer jet. -/
theorem through {g : Hy (F → G)} (h : SJ b n S x 1 f) (j : JetAt b n A g (f x)) :
    SJ b n S x A (fun y => g (f y)) :=
  h.jet.comp_left (j.congr_point (.of_forall (by simp))) (.const _)

/-- Reparametrization in scaled variables. -/
theorem pull {T : Hy (G ≃L[ℝ] G)} {y : Hy G} {g : Hy (G → F)}
    (h : SJ b n S x A f) (φ : Hy (G → E))
    (hj : JetAt b n 1 φ 0) (h0 : Ev (φ 0 = 0))
    (he : Ev (∀ z, g (y + T z) = f (x + S (φ z)))) :
    SJ b n T y A g := by
  refine (hj.comp_left (h.jet.congr_point (h0.mono Eq.symm)) (.const _)).congr ?_
  exact he.mono fun he => .of_forall he

theorem pull_clm {T : Hy (G ≃L[ℝ] G)} {y : Hy G} {g : Hy (G → F)}
    (h : SJ b n S x A f) (L : G →L[ℝ] E)
    (he : Ev (∀ z, g (y + T z) = f (x + S (L z)))) :
    SJ b n T y A g :=
  h.pull L (.of_clm (.const _) (.const _)) (.of_forall (map_zero _)) he

protected theorem id (hx : ‖x‖ ≲[b] A) (hs : ‖S.toContinuousLinearMap‖ ≲[b] A) :
    SJ b n S x A (fun y => y) :=
  (JetAt.const hx).add (.of_clm hs (by simp only [map_zero, norm_zero]; exact .zero))

theorem unit : SJ b n (.refl ℝ E) x A f ↔ JetAt b n A f x := by
  constructor
  · intro h
    have j := (h.jet.congr_point (y := -x + x) (.of_forall (by simp))).comp_add_left (-x)
    simpa using j
  · intro j
    exact (j.congr_point (y := x + 0) (.of_forall (by simp))).comp_add_left x

theorem dir (h : SJ b (n+1) S x A f) (v : Hy E) (hv : ‖S.symm v‖ ≲[b] B) :
    SJ b n S x (B * A) (fun y => fderiv ℝ f y v) := by
  refine (h.jet.fderiv.clm_apply_const hv).congr ?_
  filter_upwards [h.cd] with i hi
  have ht : Tendsto (fun y => x + S y) (𝓝 0) (𝓝 x) := by
    simpa using! ((continuous_const (y := x)).add S.continuous).tendsto (0 : E)
  filter_upwards [ht.eventually (hi.eventually (by simp))] with y hy
  have d := (hy.differentiableAt (by simp)).hasFDerivAt.comp y
    ((S.hasFDerivAt (x := y)).const_add x)
  rw [show (fun y => f (x + S y)) = f ∘ (fun y => x + S y) from rfl, d.fderiv]
  simp

variable {δ δ' : Hy ℝ}

protected theorem fderiv (h : SJ b (n+1) (sc δ) x A f) (hp : Ev (δ ≠ 0)) :
    SJ b n (sc δ) x (δ⁻¹ * A) (fderiv ℝ f) := by
  refine (h.jet.fderiv.const_smul (.refl δ⁻¹)).congr ?_
  filter_upwards [h.cd, hp] with i hi hp
  have ht : Tendsto (fun y => x + sc δ y) (𝓝 0) (𝓝 x) := by
    simpa using! ((continuous_const (y := x)).add (sc δ).continuous).tendsto (0 : E)
  filter_upwards [ht.eventually (hi.eventually (by simp))] with y hy
  have d := (hy.differentiableAt (by simp)).hasFDerivAt.comp y
    (((sc δ).hasFDerivAt (x := y)).const_add x)
  rw [show (fun y => f (x + sc δ y)) = f ∘ (fun y => x + sc δ y) from rfl, d.fderiv]
  ext
  simp [sc_apply hp, inv_smul_smul₀ hp]

theorem sc_jet (hp : Ev (δ ≠ 0)) :
    SJ b n (sc δ) x A f ↔ JetAt b n A (fun y => f (x + δ • y)) 0 := by
  constructor <;> intro h
  · refine h.jet.congr ?_
    filter_upwards [hp] with i hi
    exact .of_forall fun _ => by simp only [sc_apply hi]
  · refine h.congr ?_
    filter_upwards [hp] with i hi
    exact .of_forall fun _ => by simp only [sc_apply hi]

theorem sc_id (hp : Ev (δ ≠ 0)) (hd : δ ≲[b] A) (hx : ‖x‖ ≲[b] A) :
    SJ b n (sc δ) x A (fun y => y) := by
  have h : JetAt b n 1 (fun y : E => y) 0 := .id (.const _)
  exact (sc_jet hp).mpr (.add (.const hx) (by simpa using h.const_smul hd))

theorem sc_reduce (h : SJ b n (sc δ) x A f) (hp : Ev (δ ≠ 0)) (hp' : Ev (δ' ≠ 0))
    (hle : δ' ≲[b] δ) : SJ b n (sc δ') x A f := by
  refine h.pull (fun y => (δ' / δ) • y) ?_ (.of_forall (smul_zero _)) ?_
  · have j : JetAt b n 1 (fun y : E => y) 0 := .id (.const _)
    simpa only [one_mul] using j.const_smul (show δ' / δ ≲[b] 1 by ugrow [hle])
  · filter_upwards [hp, hp'] with i hi hi' z
    rw [sc_apply hi', sc_apply hi, smul_smul, mul_div_cancel₀ _ hi]

theorem sc_macro (h : JetAt b n A f x) (hp : Ev (δ ≠ 0)) (hd : δ ≲[b] 1) :
    SJ b n (sc δ) x A f := by
  have u : (sc (E := E) 1) = .refl ℝ E := by ext; rw [sc_apply one_ne_zero]; simp
  exact sc_reduce (by simpa only [u, unit]) (.of_forall one_ne_zero) hp hd

theorem sc_dilate (hp : Ev (δ ≠ 0)) {y : Hy E} (hy : Ev (δ • y = x)) :
    SJ b n (sc δ) x A f ↔ JetAt b n A (fun z => f (δ • z)) y := by
  rw [sc_jet hp]
  constructor
  · intro h
    refine ((h.congr_point (y := -y + y) (.of_forall (by simp))).comp_add_left (-y)).congr ?_
    filter_upwards [hy] with i hi
    exact .of_forall fun _ => by simp [smul_add, hi]
  · intro h
    refine ((h.congr_point (y := y + 0) (.of_forall (by simp))).comp_add_left y).congr ?_
    filter_upwards [hy] with i hi
    exact .of_forall fun _ => by simp [smul_add, hi]

protected theorem pd {x : Hy X4} {f : Hy (X4 → F)}
    (h : SJ b (n+1) (sc δ) x A f) (hp : Ev (δ ≠ 0)) (i : Fin 4) :
    SJ b n (sc δ) x (δ⁻¹ * A) (pd i f) :=
  (h.fderiv hp).map (ContinuousLinearMap.apply ℝ F _)

end SJ

/-! ## Phase-space derivatives -/

abbrev Ix4 := Fin 4

def basisV (i : Ix4) : X4 := Pi.single i 1

def sc2 (δ k : ℝ) : Phase ≃L[ℝ] Phase :=
  (sc δ).prodCongr (sc k)

theorem sc2_apply (δ k : ℝ) (z : Phase) : sc2 δ k z = (sc δ z.1, sc k z.2) := rfl
theorem sc2_symm_apply (δ k : ℝ) (z : Phase) :
    (sc2 δ k).symm z = ((sc δ).symm z.1, (sc k).symm z.2) := rfl

variable {δ k : Hy ℝ} {z : Hy Phase} {a : Hy (Phase → F)}

def dx (i : Ix4) (a : Phase → F) (z : Phase) : F := pd i (fun x => a (x, z.2)) z.1

theorem dx_eq {a : Phase → F} {z : Phase} (h : DifferentiableAt ℝ a z) (i : Ix4) :
    dx i a z = fderiv ℝ a z (basisV i, 0) := by
  unfold dx pd
  rw [show (fun x => a (x, z.2)) = a ∘ _ from rfl,
    (h.hasFDerivAt.comp _ ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))).fderiv]
  rfl

theorem SJ.slice_fst (h : SJ b n (sc2 δ k) z A a) :
    SJ b n (sc δ) z.1 A (fun x => a (x, z.2)) :=
  h.pull_clm (.inl ℝ X4 X4) (.of_forall (by
    intro _ w
    apply congrArg
    simp [sc2_apply, Prod.ext_iff]))

theorem SJ.of_fst {f : Hy (X4 → F)} (h : SJ b n (sc δ) z.1 A f) :
    SJ b n (sc2 δ k) z A (fun p => f p.1) :=
  h.pull_clm (.fst ℝ X4 X4) (.of_forall (by intro _ w; rfl))

def dv (i : Ix4) (a : Phase → F) (z : Phase) : F := pd i (fun ξ => a (z.1, ξ)) z.2

theorem dv_eq {a : Phase → F} {z : Phase} (h : DifferentiableAt ℝ a z) (i : Ix4) :
    dv i a z = fderiv ℝ a z (0, basisV i) := by
  unfold dv pd
  rw [show (fun ξ => a (z.1, ξ)) = a ∘ _ from rfl,
    (h.hasFDerivAt.comp _ ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv]
  rfl

theorem SJ.slice_snd (h : SJ b n (sc2 δ k) z A a) :
    SJ b n (sc k) z.2 A (fun ξ => a (z.1, ξ)) :=
  h.pull_clm (.inr ℝ X4 X4) (.of_forall (by
    intro _ w
    apply congrArg
    simp [sc2_apply, Prod.ext_iff]))

theorem SJ.of_snd {f : Hy (X4 → F)} (h : SJ b n (sc k) z.2 A f) :
    SJ b n (sc2 δ k) z A (fun p => f p.2) :=
  h.pull_clm (.snd ℝ X4 X4) (.of_forall (by intro _ w; rfl))

theorem SJ.dx (h : SJ b (n+1) (sc2 δ k) z A a) (hp : Ev (δ ≠ 0)) (i : Ix4) :
    SJ b n (sc2 δ k) z (δ⁻¹ * A) (dx i a) := by
  let e : Phase := (basisV i, 0)
  have eq : Ev ((sc2 δ k).symm e = δ⁻¹ • e) := by
    filter_upwards [hp] with _ hi
    simp [e, sc2_symm_apply, sc_symm_apply hi]
  refine (h.dir e (B := δ⁻¹) (by vgrow [eq])).congr ?_
  filter_upwards [h.cd] with _ hc
  exact (hc.eventually (by simp)).mono fun _ hd => dx_eq (hd.differentiableAt (by simp)) i

theorem SJ.dv (h : SJ b (n+1) (sc2 δ k) z A a) (hp : Ev (k ≠ 0)) (i : Ix4) :
    SJ b n (sc2 δ k) z (k⁻¹ * A) (dv i a) := by
  let e : Phase := (0, basisV i)
  have eq : Ev ((sc2 δ k).symm e = k⁻¹ • e) := by
    filter_upwards [hp] with _ hi
    simp [e, sc2_symm_apply, sc_symm_apply hi]
  refine (h.dir e (B := k⁻¹) (by vgrow [eq])).congr ?_
  filter_upwards [h.cd] with _ hc
  exact (hc.eventually (by simp)).mono fun _ hd => dv_eq (hd.differentiableAt (by simp)) i

/-! ## Magnitude bounds -/

section
omit [NormedSpace ℝ F]
variable {u v : Hy F}

theorem mag_le (h : Ev (‖u‖ ≤ A)) : ‖u‖ ≲[b] A :=
  .of_le (.of_forall (norm_nonneg _)) h

theorem mag_eq (e : Ev (u = v)) (h : ‖v‖ ≲[b] A) : ‖u‖ ≲[b] A :=
  (mag_le (e.mono fun h => (congrArg norm h).le)).trans h

theorem mag_add (h : ‖u‖ ≲[b] A) (j : ‖v‖ ≲[b] A) : ‖u + v‖ ≲[b] A :=
  (mag_le (.of_forall (norm_add_le _ _))).trans (h.add j)

theorem mag_sub (h : ‖u‖ ≲[b] A) (j : ‖v‖ ≲[b] A) : ‖u - v‖ ≲[b] A :=
  (mag_le (.of_forall (norm_sub_le _ _))).trans (h.add j)

theorem mag_sum {ι : Type} {s : Finset ι} {f : Hy (ι → F)}
    (h : ∀ i ∈ s, ‖f i‖ ≲[b] A) : ‖∑ i ∈ s, f i‖ ≲[b] A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, norm_zero]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact mag_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

end

theorem mag_smul {t : Hy ℝ} {u : Hy F}
    (h : t ≲[b] A) (j : ‖u‖ ≲[b] B) : ‖t • u‖ ≲[b] A * B :=
  (mag_le (.of_forall (norm_smul_le _ _))).trans (h.abs.mul j)

/-! ## Taylor -/

theorem mvt {t : Hy ℝ} (ht : Ev (t ∈ Icc (0:ℝ) 1)) (p q : Hy (ℝ → F))
    (h : ∀ s : Hy ℝ, Ev (s ∈ Icc (0:ℝ) 1) →
      Ev (HasDerivAt p (q s) s) ∧ ‖q s‖ ≲[b] A) :
    ‖p t - p 0‖ ≲[b] A := by
  have hd : Ev (∀ s ∈ Icc (0:ℝ) 1, HasDerivAt p (q s) s) :=
    ev_forall.mpr fun s => ev_imp.mpr fun hs => (h s hs).1
  obtain ⟨C, hb, hp, hc⟩ := b.uniform (· ∈ Icc (0:ℝ) 1) (fun s => ‖q s‖) (fun _ => A)
    fun s hs => (h s hs).2
  refine ⟨C, hb, hp, ?_⟩
  filter_upwards [hp, hc, ht, hd] with i hp hc ht hd
  rw [abs_norm]
  grw [Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd s hs).hasDerivWithinAt)
    (fun s hs => (le_abs_self _).trans (hc s hs)) (convex_Icc ..)
    (left_mem_Icc.mpr zero_le_one) ht]
  rw [sub_zero, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_right (by positivity) ht.2

private theorem line_diff {x v : X4} {f : X4 → F} {t : ℝ}
    (hd : DifferentiableAt ℝ f (x + t • v)) :
    HasDerivAt (fun s => f (x + s • v))
      (∑ i, v i • pd i f (x + t • v)) t := by
  rw [← fderiv_apply_eq_sum_pd]
  exact hd.hasFDerivAt.comp_hasDerivAt t (by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x)

variable {x v : Hy X4} {f : Hy (X4 → F)}

theorem line_le (h : ∀ s : Hy ℝ, Ev (s ∈ Icc (0:ℝ) 1) →
      Ev (DifferentiableAt ℝ f (x + s • v)) ∧
      ∀ i : Ix4, ‖pd i f (x + s • v)‖ ≲[b] A)
    {t : Hy ℝ} (ht : Ev (t ∈ Icc (0:ℝ) 1)) :
    ‖f (x + t • v) - f x‖ ≲[b] ‖v‖ * A := by
  simpa only [zero_smul, add_zero] using mvt (A := ‖v‖ * A) ht
    (fun s => f (x + s • v)) (fun s => ∑ i, v i • pd i f (x + s • v)) fun s hs =>
      ⟨(h s hs).1.mono fun hd => line_diff hd,
       mag_sum fun i _ => mag_smul (by vgrow []) ((h s hs).2 i)⟩

private theorem taylor_one
    (h : ∀ s : Hy ℝ, Ev (s ∈ Icc (0:ℝ) 1) →
      Ev (ContDiffAt ℝ 2 f (x + s • v)) ∧
      ∀ i j : Ix4, ‖pd j (pd i f) (x + s • v)‖ ≲[b] A)
    {t : Hy ℝ} (ht : Ev (t ∈ Icc (0:ℝ) 1)) :
    ‖f (x + t • v) - t • (∑ i, v i • pd i f x) - f x‖ ≲[b] ‖v‖ * (‖v‖ * A) := by
  refine mag_eq (v := f (x + t • v) - t • (∑ i, v i • pd i f x)
    - (f (x + (0:ℝ) • v) - (0:ℝ) • (∑ i, v i • pd i f x))) (.of_forall (by simp)) ?_
  refine mvt ht (fun s => f (x + s • v) - s • (∑ i, v i • pd i f x))
    (fun s => ∑ i, v i • (pd i f (x + s • v) - pd i f x)) ?_
  intro s hs
  constructor
  · filter_upwards [(h s hs).1] with i hd
    simpa only [one_smul, smul_sub, Finset.sum_sub_distrib] using!
      (line_diff (hd.differentiableAt (by decide))).sub
        ((hasDerivAt_id' s).smul_const (∑ i, v i • pd i f x))
  · refine mag_sum fun i _ => mag_smul (by vgrow []) (line_le ?_ hs)
    intro u hu
    exact ⟨(h u hu).1.mono fun hd => (hd.pd i (show 1 + 1 ≤ _ by decide)).differentiableAt (by decide),
      (h u hu).2 i⟩

def taylorTwo (f : X4 → F) (x v : X4) : F :=
  f x + ∑ i, v i • pd i f x
    + (1/2 : ℝ) • (∑ i, v i • ∑ j, v j • pd j (pd i f) x)

/-- Taylor expansion through order two, pointwise given segment estimates. -/
theorem taylor_two
    (h : ∀ s : Hy ℝ, Ev (s ∈ Icc (0:ℝ) 1) →
      Ev (ContDiffAt ℝ 3 f (x + s • v)) ∧
      ∀ i j l : Ix4, ‖pd l (pd j (pd i f)) (x + s • v)‖ ≲[b] A) :
    ‖f (x + v) - taylorTwo f x v‖ ≲[b] ‖v‖ ^ 3 * A := by
  let α : Hy F := ∑ i, v i • pd i f x
  let β : Hy F := ∑ i, v i • ∑ j, v j • pd j (pd i f) x
  let p : Hy (ℝ → F) := fun s => f (x + s • v) - s • α - (s^2/2) • β
  refine mag_eq (v := p 1 - p 0) (.of_forall ?_) ?_
  · intro i
    change f (x+v) - (f x + α + (1/2 : ℝ) • β) = _
    simp [p]
    abel
  rw [show (fun [UIdx] => ‖v‖ ^ 3 * A) = (fun [UIdx] => ‖v‖ * (‖v‖ * (‖v‖ * A))) by funext; ring]
  refine mvt (.of_forall (right_mem_Icc.mpr zero_le_one)) p
    (fun s => ∑ i, v i • (pd i f (x + s • v)
      - s • (∑ j, v j • pd j (pd i f) x) - pd i f x)) ?_
  intro s hs
  constructor
  · filter_upwards [(h s hs).1] with i hd
    have hq : HasDerivAt (fun t => t^2 / 2) s s := by
      simpa using! ((hasDerivAt_id' s).pow 2).div_const 2
    have hu := ((line_diff (hd.differentiableAt (by decide))).sub
      ((hasDerivAt_id' s).smul_const α)).sub (hq.smul_const β)
    rw [one_smul] at hu
    simp only [smul_sub, Finset.sum_sub_distrib, ← smul_comm s, ← Finset.smul_sum]
    rw [sub_right_comm]
    exact hu
  · refine mag_sum fun i _ => mag_smul (by vgrow []) (taylor_one ?_ hs)
    exact fun u hu => ⟨(h u hu).1.mono fun hd => hd.pd i (by decide), (h u hu).2 i⟩

/-! ## Algebraic simplification -/

theorem CM.sum_apply {ι : Type} (s : Finset ι) (f : ι → CM) (x : CV) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (act.flip x) f s

namespace Project

def c (i : Fin 10) (x : CV) : ℂ := coords x i

theorem ext {x y : CV} (h : ∀ i, c i x = c i y) : x = y :=
  coords.injective (funext h)

variable (i : Fin 10) (x y : CV)

theorem zero : c i 0 = 0 := rfl
theorem add : c i (x + y) = c i x + c i y := rfl
theorem sub : c i (x - y) = c i x - c i y := rfl
theorem neg : c i (-x) = -c i x := rfl
theorem csmul (r : ℂ) : c i (r • x) = r * c i x := rfl
theorem smul (r : ℝ) : c i (r • x) = r * c i x :=
  by rw [← Complex.coe_smul, csmul]
theorem sum {ι : Type} (s : Finset ι) (f : ι → CV) :
    c i (∑ j ∈ s, f j) = ∑ j ∈ s, c i (f j) := by
  simp only [c, map_sum, Finset.sum_apply]

end Project

/-- For identities in `CM`, `CV`. Test on arbitrary vector, evaluate linear
operations under coordinate projection, then `tensor_ring`. As there, use
matching syntax for terms, indices and instances (`Ix4` vs `Fin 4` etc.). -/
scoped macro "cm_ring" : tactic =>
  `(tactic|
    (first | (apply CM.ext; intro) | skip
     apply Project.ext
     intro
     simp (config := { failIfUnchanged := false }) only [
       CM.mul_apply, CM.one_apply, CM.zero_apply, CM.add_apply,
       CM.sub_apply, CM.neg_apply, CM.smul_apply, CM.csmul_apply, CM.sum_apply,
       CM.apply_zero, CM.apply_add, CM.apply_sub, CM.apply_neg,
       CM.apply_smul, CM.apply_csmul, CM.apply_sum,
       Project.zero, Project.add, Project.sub, Project.neg, Project.smul,
       Project.csmul, Project.sum,
       Complex.real_smul,
       Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_ofNat,
       Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul,
       Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_sum]
     <;> tensor_ring [Complex.I_mul_I]))

/-! ## Truncated symbol composition -/

abbrev Code := Phase → CM

def oneTerm (p q : Code) (z : Phase) : CM :=
  (-Complex.I) • ∑ i, dv i p z * dx i q z

def twoTerm (p q : Code) (z : Phase) : CM :=
  (-1 / 2 : ℝ) • ∑ i, ∑ j, dv i (dv j p) z * dx i (dx j q) z

def cap (p q : Code) (z : Phase) := oneTerm p q z + twoTerm p q z

/-- `sharp p q` is formal composition of left symbols through order two. -/
def sharp (p q : Code) (z : Phase) := p z * q z + cap p q z

section Estimates

variable {p q : Hy Code}

/-- Convenient variant of `SJ.sum` on a finite index set. -/
theorem SJ.total {ι : Type} [Fintype ι] {p : Hy (ι → E → F)} {x : Hy E}
    (h : ∀ i, SJ b n S x A (p i)) :
    SJ b n S x A (fun z => ∑ i, p i z) :=
  SJ.sum fun i _ => h i

/-- Multiplication by a standard complex constant. -/
theorem SJ.cs (c : ℂ) (h : SJ b n (sc2 δ k) z A p) :
    SJ b n (sc2 δ k) z A (fun z => c • p z) :=
  h.map (.lsmul ℝ ℂ c)

theorem SJ.rs {x : Hy E} (r : ℝ) (h : SJ b n S x A g) :
    SJ b n S x A (fun z => r • g z) :=
  h.map (.lsmul ℝ ℝ r)

theorem sj_oneTerm (hp : ∀ i, SJ b n (sc2 δ k) z A (dv i p))
    (hq : ∀ i, SJ b n (sc2 δ k) z B (dx i q)) :
    SJ b n (sc2 δ k) z (A * B) (oneTerm p q) := by
  unfold oneTerm
  exact .cs _ (.total fun i => (hp i).mul (hq i))

theorem sj_twoTerm (hd : Ev (δ ≠ 0)) (hk : Ev (k ≠ 0))
    (hp : ∀ i, SJ b (n+1) (sc2 δ k) z A (dv i p))
    (hq : ∀ i, SJ b (n+1) (sc2 δ k) z B (dx i q)) :
    SJ b n (sc2 δ k) z ((δ * k)⁻¹ * (A * B)) (twoTerm p q) := by
  unfold twoTerm
  apply SJ.rs
  apply SJ.total
  intro i
  apply SJ.total
  intro j
  exact (((hp j).dv hk i).mul ((hq j).dx hd i)).mono (by ugrow [])

theorem sj_cap (ht : 1 ≲[b] δ * k)
    (hp : ∀ i, SJ b (n+1) (sc2 δ k) z A (dv i p))
    (hq : ∀ i, SJ b (n+1) (sc2 δ k) z B (dx i q)) :
    SJ b n (sc2 δ k) z (A * B) (cap p q) := by
  exact (sj_oneTerm (fun i => (hp i).lower (Nat.le_succ _))
    (fun i => (hq i).lower (Nat.le_succ _))).add
    ((sj_twoTerm (by ugrow [ht]) (by ugrow [ht]) hp hq).mono (by ugrow [ht]))

end Estimates

section Locality

variable {z : Phase} {p p' q q' : Code}

theorem sharp_congr_v
    (hp : (fun ξ => p' (z.1, ξ)) =ᶠ[𝓝 z.2] fun ξ => p (z.1, ξ)) :
    sharp p' q z = sharp p q z := by
  have h1 (i) : dv i p' z = dv i p z := hp.pd_eq
  have h2 (i j) : dv i (dv j p') z = dv i (dv j p) z := (hp.pd j).pd_eq
  have h0 : p' z = p z := hp.self_of_nhds
  simp only [sharp, cap, oneTerm, twoTerm, h0, h2, h1]

theorem sharp_congr_x
    (hq : (fun x => q' (x, z.2)) =ᶠ[𝓝 z.1] fun x => q (x, z.2)) :
    sharp p q' z = sharp p q z := by
  have h1 (i) : dx i q' z = dx i q z := hq.pd_eq
  have h2 (i j) : dx i (dx j q') z = dx i (dx j q) z := (hq.pd j).pd_eq
  have h0 : q' z = q z := hq.self_of_nhds
  simp only [sharp, cap, oneTerm, twoTerm, h0, h2, h1]

end Locality

section CapLeft

variable {p p' q : Code} {z : Phase}

theorem cap_sub_left
    (hp : ContDiffAt ℝ 2 (fun ξ => p (z.1, ξ)) z.2)
    (hp' : ContDiffAt ℝ 2 (fun ξ => p' (z.1, ξ)) z.2) :
    cap (fun z => p z - p' z) q z = cap p q z - cap p' q z := by
  let r (z : Phase) := p z - p' z
  have h (i) : (fun ξ => dv i r (z.1, ξ)) =ᶠ[𝓝 z.2]
      (fun ξ => dv i p (z.1, ξ)) - (fun ξ => dv i p' (z.1, ξ)) := by
    filter_upwards [hp.eventually (by decide), hp'.eventually (by decide)] with _ h h'
    exact pd_sub (i := i) (h.differentiableAt (by decide)) (h'.differentiableAt (by decide))
  have h1 (i) : dv i r z = dv i p z - dv i p' z := (h i).eq_of_nhds
  have h2 (i j) : dv i (dv j r) z = dv i (dv j p) z - dv i (dv j p') z :=
    (h j).pd_eq.trans (pd_sub
      ((hp.pd j (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by decide))
      ((hp'.pd j (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by decide)))
  change cap r q z = _
  simp only [cap, oneTerm, twoTerm, h1, h2]
  cm_ring

theorem cap_smul_left (χ : X4 → ℝ) (p q : Code) (z : Phase) :
    cap (fun z => χ z.1 • p z) q z = χ z.1 • cap p q z := by
  have h (p : Code) (i) : dv i (fun z => χ z.1 • p z) = fun z => χ z.1 • dv i p z := by
    funext z
    exact pd_fun_const_smul (f := fun ξ => p (z.1, ξ)) (i := i) (x := z.2) (χ z.1)
  unfold cap oneTerm twoTerm
  simp only [h]
  cm_ring

end CapLeft

theorem sharp_zero_left (q : Code) (z : Phase) : sharp (fun _ => 0) q z = 0 := by
  have h (i) : dv i (fun _ => (0 : CM)) = fun _ => 0 := by
    funext z; simp [dv, pd]
  simp [sharp, cap, oneTerm, twoTerm, h]

theorem sharp_zero_right (p : Code) (z : Phase) : sharp p (fun _ => 0) z = 0 := by
  have h (i) : dx i (fun _ => (0 : CM)) = fun _ => 0 := by
    funext z; simp [dx, pd]
  simp [sharp, cap, oneTerm, twoTerm, h]

end

open Ultra _root_.Filter _root_.Set
open Complex (I)
open scoped Topology _root_.ContDiff RealInnerProductSpace
open scoped FastInstances FastInstances.Normed Matrix Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise Speed

sb_fix_matrix

variable {i j : Ix4} {x ξ : X4} {n : ℕ∞ω}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Orders of derivatives in a second-order operator. Ordered pairs. -/
abbrev Wd := Unit ⊕ Ix4 ⊕ Ix4 × Ix4

namespace Wd

@[match_pattern] abbrev nil : Wd := .inl ()
@[match_pattern] abbrev one (i : Ix4) : Wd := .inr (.inl i)
@[match_pattern] abbrev two (i j : Ix4) : Wd := .inr (.inr (i, j))

@[elab_as_elim]
theorem split {p : Wd → Prop} (w : Wd) (nil : p nil)
    (one : ∀ i, p (one i)) (two : ∀ i j, p (two i j)) : p w := by
  rcases w with _|i|⟨i, j⟩
  · exact nil
  · exact one i
  · exact two i j

theorem sum {M : Type} [AddCommMonoid M] (f : Wd → M) :
    ∑ w, f w = f nil + ((∑ i, f (one i)) + ∑ i, ∑ j, f (two i j)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique]

def l : Wd → List Ix4
  | nil => []
  | one i => [i]
  | two i j => [i, j]

abbrev len (w : Wd) : ℕ := w.l.length

theorem len_le (w : Wd) : w.len ≤ 2 := by
  cases w using Wd.split <;> simp [len, l]

theorem ord_le (w : Wd) : (w.len : ℕ∞ω) ≤ 2 := by
  exact_mod_cast w.len_le

end Wd

def ifreq (i : Ix4) : X4 →L[ℝ] ℂ :=
  I • Complex.ofRealCLM.comp (.proj i)

theorem ifreq_eq (i : Ix4) (ξ : X4) : ifreq i ξ = I * ξ i := rfl

theorem pd_ifreq : pd i (ifreq j) ξ = if j = i then I else 0 := by
  rw [pd_clm, ifreq_eq, Pi.single_apply]; split <;> simp

def mon (w : Wd) (ξ : X4) : ℂ :=
  match w with
  | .nil => 1
  | .one i => ifreq i ξ
  | .two i j => ifreq i ξ * ifreq j ξ

theorem cd_mon (w : Wd) : ContDiff ℝ n (mon w) := by
  cases w using Wd.split with
  | nil => exact contDiff_const
  | one i => exact (ifreq i).contDiff
  | two i j => exact (ifreq i).contDiff.mul (ifreq j).contDiff

def iph (ξ : X4) : X4 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun x := I * (ξ ⬝ᵥ x)
      map_add' := by intros; rw [dotProduct_add]; push_cast; ring
      map_smul' := by intros; rw [dotProduct_smul]; simp [smul_eq_mul]; ring }

def plane (ξ x : X4) : ℂ := Complex.exp (iph ξ x)

theorem plane_eq : plane ξ x = Complex.exp (I * (ξ ⬝ᵥ x)) := rfl

@[simp] theorem norm_plane : ‖plane ξ x‖ = 1 := by
  simp [plane_eq, Complex.norm_exp]

theorem plane_add (ξ x y : X4) : plane ξ (x+y) = plane ξ x * plane ξ y := by
  rw [plane, map_add, Complex.exp_add]; rfl

theorem cd_plane (ξ : X4) : ContDiff ℝ n (plane ξ) := (iph ξ).contDiff.cexp

theorem diff_plane : DifferentiableAt ℝ (plane ξ) x :=
  (iph ξ).differentiableAt.cexp

theorem pd_plane (ξ : X4) (i : Ix4) :
    pd i (plane ξ) = fun x => plane ξ x * ifreq i ξ := by
  funext x
  exact (iph ξ).hasFDerivAt.cexp.pd.trans (by
    change _ * (I * (ξ ⬝ᵥ Pi.single i 1)) = _
    rw [dotProduct_single, mul_one]; rfl)

theorem pds_plane (ξ : X4) (w : Wd) :
    pds w.l (plane ξ) x = plane ξ x * mon w ξ := by
  cases w using Wd.split with
  | nil => simp [Wd.l, mon]
  | one i => simp [Wd.l, pds_cons, pd_plane, mon]
  | two i j =>
    simp only [Wd.l, pds_cons, pds_nil]
    rw [pd_plane, pd_fun_mul diff_plane (differentiableAt_const _), pd_plane, pd_const,
      mul_zero, add_zero, mul_assoc]; rfl

section Products

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] {f : X4 → F}

theorem pds_plane_const (ξ : X4) (w : Wd) (v : F) :
    pds w.l (fun y => plane ξ y • v) x = plane ξ x • mon w ξ • v :=
  (pds_clm_comp ((ContinuousLinearMap.lsmul ℝ ℂ).flip v) (cd_plane ξ).contDiffAt).trans (by
    rw [pds_plane, smul_smul]; rfl)

theorem pd_plane_mul (ξ : X4) (hf : DifferentiableAt ℝ f x) (i : Ix4) :
    pd i (fun y => plane ξ y • f y) x = plane ξ x • (ifreq i ξ • f x + pd i f x) := by
  rw [pd_csmul diff_plane hf, pd_plane, smul_add, smul_smul]

theorem pd_plane_two (ξ : X4) (hf : ContDiffAt ℝ 2 f x) (i j : Ix4) :
    pd i (pd j (fun y => plane ξ y • f y)) x =
      plane ξ x • (ifreq i ξ • (ifreq j ξ • f x + pd j f x)
        + (ifreq j ξ • pd i f x + pd i (pd j f) x)) := by
  let L := ContinuousLinearMap.lsmul ℝ ℂ (ifreq j ξ) (E := F)
  have he : pd j (fun y => plane ξ y • f y) =ᶠ[𝓝 x]
      fun y => plane ξ y • (L (f y) + pd j f y) :=
    (hf.eventually (by decide)).mono fun _ h =>
      pd_plane_mul ξ (h.differentiableAt (by decide)) j
  have h := hf.differentiableAt (by decide)
  have h1 : DifferentiableAt ℝ (fun y => L (f y)) x := L.differentiableAt.comp x h
  have h2 := (hf.pd j (by decide : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by decide)
  rw [he.pd_eq, pd_plane_mul _ (h1.fun_add h2), pd_fun_add h1 h2, pd_clm_comp L h]
  rfl

end Products

/-! ## Operator -/

structure Op where
  c : Wd → X4 → CM

namespace Op
open Adj.Extensions

variable (P : Op)

def run (u : X4 → CV) (x : X4) : CV :=
  -∑ w : Wd, P.c w x (pds w.l u x)

def sym (z : Phase) : CM :=
  -∑ w : Wd, mon w z.2 • P.c w z.1

variable {u v : X4 → CV} {ι : Type}

theorem run_add (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    P.run (fun y => u y + v y) x = P.run u x + P.run v x := by
  unfold run
  simp_rw [show ∀ w : Wd, pds w.l (fun y => u y + v y) x = _ from
    fun w => pds_fun_add (hu.of_le w.ord_le) (hv.of_le w.ord_le)]
  rw [← neg_add, ← Finset.sum_add_distrib]
  simp only [CM.apply_add]

theorem run_neg :
    P.run (fun y => -u y) x = -P.run u x := by
  simp [run, pds_fun_neg, Finset.sum_neg_distrib]

theorem run_sub (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    P.run (fun y => u y - v y) x = P.run u x - P.run v x := by
  simp only [sub_eq_add_neg, P.run_add hu (v := fun y => -v y) hv.neg, run_neg]

theorem run_smul (r : ℝ) :
    P.run (fun y => r • u y) x = r • P.run u x := by
  simp only [run, pds_fun_const_smul, CM.apply_smul, smul_neg, Finset.smul_sum]

theorem run_zero : P.run (fun _ => 0) x = 0 := by
  simpa using (P.run_smul (u := fun _ => 0) (x := x) 0)

theorem run_congr (hu : u =ᶠ[𝓝 x] v) : P.run u x = P.run v x := by
  simp only [run, hu.pds_eq]

theorem run_sum {s : Finset ι} {f : ι → X4 → CV}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    P.run (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, P.run (f i) x := by
  have h (w : Wd) : pds w.l (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, pds w.l (f i) x :=
    pds_fun_sum fun i hi => (hf i hi).of_le w.ord_le
  simp only [run, h, CM.apply_sum, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

theorem cd_run (hc : ∀ w, ContDiff ℝ n (P.c w))
    (hu : ContDiff ℝ (n + 2) u) : ContDiff ℝ n (P.run u) :=
  (ContDiff.sum fun w _ => (hc w).cm (hu.pds _ (by gcongr; exact w.ord_le))).neg

theorem run_plane (ξ x : X4) (v : CV) :
    P.run (fun y => plane ξ y • v) x = plane ξ x • P.sym (x, ξ) v := by
  simp only [run, sym, pds_plane_const, CM.neg_apply, CM.csmul_apply,
    CM.sum_apply, CM.apply_csmul, smul_neg, Finset.smul_sum]

/-! ## Frequency derivatives of symbol -/

theorem freqWd (x ξ : X4) (l : List Ix4) :
    pds l (fun η => P.sym (x, η)) ξ =
      -∑ w, pds l (mon w) ξ • P.c w x := by
  let L (w : Wd) : ℂ →L[ℝ] CM := (ContinuousLinearMap.lsmul ℝ ℂ).flip (P.c w x)
  change pds l (fun η => -∑ w, L w (mon w η)) ξ = _
  rw [pds_fun_neg, pds_fun_sum (φ := fun w y => L w (mon w y)) fun w _ =>
    ((L w).contDiff.comp (cd_mon w)).contDiffAt]
  simp only [pds_clm_comp _ (cd_mon _).contDiffAt]
  rfl

def hess (i j : Ix4) (x : X4) : CM :=
  P.c (.two i j) x + P.c (.two j i) x

private theorem monLem (i j k : Ix4) (ξ : X4) :
    pd i (mon .nil) ξ = 0 ∧ pd i (mon (.one j)) ξ = (if j = i then I else 0) ∧
    pd i (mon (.two j k)) ξ =
      (if j = i then I else 0) * ifreq k ξ + ifreq j ξ * (if k = i then I else 0) :=
  ⟨pd_const _, pd_ifreq,
    (pd_fun_mul (ifreq j).differentiableAt (ifreq k).differentiableAt).trans
      (by rw [pd_ifreq, pd_ifreq])⟩

theorem dv_sym (i : Ix4) (z : Phase) :
    dv i P.sym z =
      -(I • (P.c (.one i) z.1 + ∑ j, ifreq j z.2 • P.hess i j z.1)) := by
  refine (P.freqWd z.1 z.2 [i]).trans ?_
  rw [Wd.sum]
  simp only [pds_cons, pds_nil, (monLem i i i _).1, (monLem i _ i _).2.1,
    (monLem i _ _ _).2.2, add_smul, Finset.sum_add_distrib, zero_smul, zero_add]
  rw [Finset.sum_comm]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold hess
  cm_ring

theorem dv2_sym (i j : Ix4) (z : Phase) :
    dv i (dv j P.sym) z = P.hess j i z.1 := by
  let L (k : Ix4) : X4 →L[ℝ] CM :=
    ((ContinuousLinearMap.lsmul ℝ ℂ).flip (P.hess j k z.1)).comp (ifreq k)
  let M : CM →L[ℝ] CM := -(ContinuousLinearMap.lsmul ℝ ℂ I)
  have e : (fun η => dv j P.sym (z.1, η)) =
      fun η => M (P.c (.one j) z.1 + (∑ k, L k) η) := by
    funext η; rw [dv_sym, sum_apply]; rfl
  rw [dv, e, pd_clm_comp M ((differentiableAt_const _).fun_add
    (∑ k, L k).differentiableAt), pd_const_add, pd_clm, sum_apply]
  have h (k : Ix4) : L k (Pi.single i 1) = if k = i then I • P.hess j k z.1 else 0 := by
    change ifreq k _ • P.hess j k z.1 = _
    rw [ifreq_eq, Pi.single_apply]; split <;> simp
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change -(I • I • (_ : CM)) = _
  simp [smul_smul]

/-! ## Exact composition -/

variable {q : Code}

theorem twoTerm_sym (hq : ContDiffAt ℝ 2 (fun y => q (y, ξ)) x) :
    twoTerm P.sym q (x, ξ) =
      -∑ i, ∑ j, P.c (.two i j) x * dx i (dx j q) (x, ξ) := by
  have e :
      ∑ i, ∑ j, P.c (.two j i) x * dx i (dx j q) (x, ξ) =
      ∑ i, ∑ j, P.c (.two i j) x * dx i (dx j q) (x, ξ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (_ * ·) (pd_comm hq _ _)
  simp only [twoTerm, dv2_sym, hess, add_mul, Finset.sum_add_distrib, e]
  cm_ring

private theorem run_planeCM (hq : ContDiffAt ℝ 2 (fun y => q (y, ξ)) x) :
    -∑ w : Wd, P.c w x * pds w.l (fun y => plane ξ y • q (y, ξ)) x =
      plane ξ x • sharp P.sym q (x, ξ) := by
  rw [Wd.sum, sharp, cap, P.twoTerm_sym hq]
  simp only [Wd.l, pds_cons, pds_nil, pd_plane_two ξ hq,
    pd_plane_mul ξ (hq.differentiableAt (by decide)), oneTerm, dv_sym, hess]
  rw [sym, Wd.sum]
  have h1 (i : Ix4) : pd i (fun y => q (y, ξ)) x = dx i q (x, ξ) := rfl
  have h2 (i j : Ix4) : pd i (pd j (fun y => q (y, ξ))) x = dx i (dx j q) (x, ξ) := rfl
  simp only [mon, h2, h1]
  cm_ring

theorem run_sharp (hq : ContDiffAt ℝ 2 (fun y => q (y, ξ)) x) (v : CV) :
    P.run (fun y => plane ξ y • q (y, ξ) v) x =
      plane ξ x • sharp P.sym q (x, ξ) v := by
  have h (w : Wd) : pds w.l (fun y => plane ξ y • q (y, ξ) v) x =
      (pds w.l (fun y => plane ξ y • q (y, ξ)) x) v :=
    pds_clm_comp (act.flip v) ((cd_plane ξ).contDiffAt.smul (hq.of_le w.ord_le))
  have := congrArg (fun a : CM => a v) (P.run_planeCM hq)
  simp only [CM.neg_apply, CM.sum_apply, CM.mul_apply, CM.csmul_apply] at this
  simp only [run, h]
  exact this

/-! ## Taylor operators -/

def xDer (i : Ix4) : Op := ⟨fun w => pd i (P.c w)⟩

theorem dx_sym {z : Phase} (hd : ∀ w, DifferentiableAt ℝ (P.c w) z.1)
    (i : Ix4) : dx i P.sym z = (P.xDer i).sym z := by
  let L (w : Wd) : CM →L[ℝ] CM := ContinuousLinearMap.lsmul ℝ ℂ (mon w z.2)
  change pd i (fun y => -∑ w, L w (P.c w y)) z.1 = _
  rw [pd_fun_neg, pd_fun_sum (φ := fun w y => L w (P.c w y)) fun w _ =>
    (L w).differentiableAt.comp z.1 (hd w)]
  simp only [pd_clm_comp _ (hd _)]
  rfl

theorem dx_germ {z : Phase} (hd : ∀ w, ContDiffAt ℝ 1 (P.c w) z.1)
    (i : Ix4) : dx i P.sym =ᶠ[𝓝 z] (P.xDer i).sym := by
  have h : ∀ᶠ y in 𝓝 z.1, ∀ w, ContDiffAt ℝ 1 (P.c w) y :=
    eventually_all.mpr fun w => (hd w).eventually (by decide)
  filter_upwards [continuous_fst.continuousAt.eventually h] with ζ hζ
  exact P.dx_sym (fun w => (hζ w).differentiableAt (by decide)) i

theorem dx_two {z : Phase} (hd : ∀ w, ContDiffAt ℝ 2 (P.c w) z.1)
    (i j : Ix4) : dx i (dx j P.sym) z = ((P.xDer j).xDer i).sym z := by
  have he : (fun x => dx j P.sym (x, z.2)) =ᶠ[𝓝 z.1] fun x => (P.xDer j).sym (x, z.2) :=
    (P.dx_germ (z := z) (fun w => (hd w).of_le (by decide)) j).comp_tendsto
      (continuous_id'.prodMk continuous_const).continuousAt
  exact he.pd_eq.trans ((P.xDer j).dx_sym (z := z) (fun w =>
    ((hd w).pd j (by decide : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by decide)) i)

def approx (x : X4) : Op :=
  ⟨fun w y => taylorTwo (P.c w) x (y - x)⟩

theorem approx_sym (hd : ∀ w, ContDiffAt ℝ 2 (P.c w) x) (y : X4) :
    (P.approx x).sym (y, ξ) =
      P.sym (x, ξ) + (∑ i : Ix4, (y-x) i • dx i P.sym (x, ξ)) +
        (1/2 : ℝ) • ∑ i : Ix4, (y-x) i • ∑ j : Ix4, (y-x) j • dx j (dx i P.sym) (x, ξ) := by
  simp only [P.dx_two (z := (x, ξ)) hd, P.dx_sym (z := (x, ξ))
    (fun w => (hd w).differentiableAt (by decide))]
  simp only [sym, approx, xDer, taylorTwo]
  simp only [smul_add, Finset.sum_add_distrib, neg_add, smul_neg, Finset.sum_neg_distrib]
  congr 3 <;> simp only [Finset.smul_sum, smul_comm (_ : ℂ) (_ : ℝ)]
  · rw [Finset.sum_comm]
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-! ## Principal and lower order -/

def leading : Op := ⟨fun w => if w.len = 2 then P.c w else fun _ => 0⟩

def lead : Code := P.leading.sym

def low : Code := fun z => P.sym z - P.lead z

theorem plus_low (z : Phase) : P.lead z + P.low z = P.sym z := add_sub_cancel ..

theorem lead_eq (z : Phase) :
    P.lead z = ∑ i : Ix4, ∑ j : Ix4, (z.2 i * z.2 j) • P.c (.two i j) z.1 := by
  rw [lead, sym, Wd.sum]
  simp [mon, leading, Wd.len, Wd.l, ifreq_eq]
  cm_ring

theorem low_eq (z : Phase) :
    P.low z = -(P.c .nil z.1 + ∑ i, ifreq i z.2 • P.c (.one i) z.1) := by
  simp [low, lead, sym, mon, leading, Wd.len, Wd.l]
  abel

end Op

/-! ## Symbol estimates -/

variable {b : Budget} {n : ℕ} {δ k A : Hy ℝ} {ξ : Hy X4} {z : Hy Phase} {P : Hy Op}

theorem sj_ifreq (hk : Ev (k ≠ 0)) (hξ : ‖ξ‖ ≲[b] k) (i : Ix4) :
    SJ b n (sc k) ξ k (ifreq i) :=
  (SJ.sc_id hk (.refl _) hξ).map _

theorem sj_mon (hk : Ev (k ≠ 0)) (hξ : ‖ξ‖ ≲[b] k) (w : Wd) :
    SJ b n (sc k) ξ (k ^ w.len) (mon w) := by
  cases w using Wd.split with
  | nil => simp only [Wd.len, Wd.l, List.length_nil, pow_zero]; exact SJ.const (.const _)
  | one i =>
    simp only [Wd.len, Wd.l, List.length_cons, List.length_nil, zero_add, pow_one]
    exact sj_ifreq hk hξ i
  | two i j =>
    change SJ b n (sc k) ξ (k^2) _
    simp only [sq]
    exact (sj_ifreq hk hξ i).mul (sj_ifreq hk hξ j)

theorem sj_sym (hk : Ev (k ≠ 0)) (hz : ‖z.2‖ ≲[b] k)
    (hc : ∀ w, SJ b n (sc δ) z.1 (A / k ^ w.len) (P.c w)) :
    SJ b n (sc2 δ k) z A P.sym := by
  unfold Op.sym
  apply SJ.neg
  apply SJ.total
  intro w
  exact ((sj_mon hk hz w).of_snd.csmul (hc w).of_fst).mono (by ugrow [])

theorem sj_dx_sym (hk : Ev (k ≠ 0)) (hz : ‖z.2‖ ≲[b] k) (i : Ix4)
    (hd : Ev (∀ w, ContDiffAt ℝ 1 (P.c w) z.1))
    (hc : ∀ w, SJ b n (sc δ) z.1 (A / k ^ w.len) (pd i (P.c w))) :
    SJ b n (sc2 δ k) z A (dx i P.sym) :=
  (sj_sym (P := P.xDer i) hk hz hc).congr (hd.mono fun h => P.dx_germ h i)

theorem sj_lead (hk : Ev (k ≠ 0)) (hz : ‖z.2‖ ≲[b] k)
    (hc : ∀ w : Wd, w.len = 2 → SJ b n (sc δ) z.1 (A / k ^ w.len) (P.c w)) :
    SJ b n (sc2 δ k) z A P.lead := by
  apply sj_sym hk hz
  intro w
  simp only [Op.leading]
  by_cases hw : w.len = 2
  · simp only [ite_eq_left hw]; exact hc w hw
  · simp only [ite_eq_right hw]; exact .zero

theorem sj_low (hk : Ev (k ≠ 0)) (hz : ‖z.2‖ ≲[b] k)
    (hc : ∀ w : Wd, w.len < 2 → SJ b n (sc δ) z.1 (A / k ^ w.len) (P.c w)) :
    SJ b n (sc2 δ k) z A P.low := by
  refine SJ.congr ?_ (.of_forall (.of_forall P.low_eq))
  apply SJ.neg
  apply SJ.add
  · exact (hc .nil (by decide)).of_fst.mono (by change A / k ^ 0 ≲[b] A; ugrow [])
  · apply SJ.total
    intro i
    exact ((sj_ifreq hk hz i).of_snd.csmul (hc (.one i) (by simp [Wd.len, Wd.l])).of_fst).mono
      (by change k * (A / k ^ 1) ≲[b] A; ugrow [])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Adj
