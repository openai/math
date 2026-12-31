module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTranslateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Charge

/-!
# Integral kernels on spatial or cylinder fields

A coefficient-space matrix (`MatOp`) underlies every operator here.
For some purposes, especially analysis at one high frequency scale,
one wants to refer instead to integral kernels. We set up a minimal API
for this, assuming kernels to be continuous. Some complements:

* The kernel represented by implanting a left quantization in a chart.
* `stepKernel`, the kernel pulled to displacement variables using the
  exponential on the sphere.
* Some estimates for `Swift`, a hypothesis of rapid spatial (or
  spacetime) decay on the scale 1/p.

Use `[KernelAPI]`. See also `Snap` for a calculus that includes
control of kernel principal terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Charge
open Micro Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open MeasureTheory

variable {I J : Type}

namespace Page

abbrev Field (d : Page) (I : Type) := Arr (d.Idx × I)

def Per [Period] {α : Type} : (d : Page) → (d.M → α) → Prop
  | .space, _ => True
  | .cyl, f => RM.Per f

def Rep [Period] [Fintype I] : (d : Page) → d.Field I → (d.M → Arr I) → Prop
  | .space => SRep
  | .cyl => CRep

/-- Chart coordinates using the representative centered at the chart. -/
def focus [Period] : (d : Page) → d.Chart → d.M → d.Vec
  | .space => SPatch.loc
  | .cyl => fun s => Patch.focus s

def weight [Period] : (d : Page) → d.Chart → (d.Vec → ℝ) → d.M → ℝ
  | .space => SPatch.weight
  | .cyl => Patch.weight

def implant [Period] : (d : Page) → d.Chart → (d.Vec → ℝ) → (d.Vec → ℝ) →
    MatOp (Λ d.dim × I) (Λ d.dim × J) →ₗ[ℂ] d.Op I J
  | .space => SPatch.implant
  | .cyl => Patch.implant

def toTor : (d : Page) → d.Chart → (d.Vec → ℝ) → d.Sym I J →ₗ[ℂ] MSym d.dim I J
  | .space => SPatch.toTor
  | .cyl => Patch.toTor

/-- Step by a signed amount in the frame. -/
def step : (d : Page) → d.Vec → d.M → d.M
  | .space, v, x => S3.exp v * x
  | .cyl, v, x => (x.1 + v 0, S3.exp (ADS.space v) * x.2)

/-- Jacobian of the exponential, restricted to a fundamental domain. -/
def spatialDensity (v : V 3) : ℝ :=
  if rad v < Real.pi then Real.sinc (rad v) ^ 2 else 0

def density [Period] : (d : Page) → d.Vec → ℝ
  | .space => spatialDensity
  | .cyl => fun v =>
    if |v 0| < Period.len / 2 then spatialDensity (ADS.space v) else 0

end Page

/-- The kernel in variables (base point, displacement). Displacement
is scaled by p, with output-minus-input convention. Thus, to evaluate
the output on a field at x, integrate the kernel in z against the
input field at `d.step (-(p⁻¹ • z)) x`. -/
def stepKernel [Period] (d : Page) (p : ℝ) (X : d.Op I J) (x : d.M) (z : d.Vec) :
    Matrix J I ℂ :=
  let v := -(p⁻¹ • z)
  (d.density v / p ^ d.dim) • kernel d X x (d.step v x)

/-- Contribution from a single chart, a left torus kernel between cutoffs
g (output) and h (input). Symbol argument is at full frequency. -/
def cellKernel [Period] [Fintype I] [Fintype J] (d : Page)
    (s : d.Chart) (g h : d.Vec → ℝ) (a : d.Sym I J)
    (x y : d.M) : Matrix J I ℂ :=
  let u := d.focus s x
  let v := d.focus s y
  (d.weight s g x / d.half s u * (d.weight s h y / d.half s v)) •
    ∑' k, osc k (u - v) • a x (d.freq s u *ᵥ freq k)

/-- Isolate one component of a matrix (use unit fiber, not bare scalar). -/
def MatOp.cell {K L : Type} (X : MatOp (K × I) (L × J)) (j : J) (i : I) :
    MatOp (K × Unit) (L × Unit) :=
  MatOp.block (fun _ _ => X.entry j i)

attribute [irreducible] stepKernel cellKernel

section Linear
variable [Period]

def kernelLin (d : Page) : d.Op I J →ₗ[ℂ] d.M → d.M → Matrix J I ℂ where
  toFun := kernel d
  map_add' X Y := by
    ext x y j i
    simp only [Pi.add_apply, Matrix.add_apply, kernel,
      Matrix.of_apply, MatOp.add_col, map_add]
    rw [show (fun k => _ + _) = (_ + _ : d.Idx → ℂ) from rfl]
    simp only [map_add, Pi.add_apply]
  map_smul' r X := by
    ext x y j i
    simp only [RingHom.id_apply, Pi.smul_apply, Matrix.smul_apply,
      kernel, Matrix.of_apply, MatOp.smul_col, map_smul, smul_eq_mul, map_mul]
    rw [show (fun k => conj r * _) =
      conj r • (fun k => conj (d.waves.fn (X.col (k,i)) x j)) from rfl]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, starRingEnd_self_apply]

theorem kernel_zero (d : Page) : kernel d (0 : d.Op I J) = 0 :=
  map_zero (kernelLin d)

theorem kernel_add (d : Page) (X Y : d.Op I J) :
    kernel d (X + Y) = kernel d X + kernel d Y := map_add (kernelLin d) X Y

theorem kernel_neg (d : Page) (X : d.Op I J) :
    kernel d (-X) = - kernel d X := map_neg (kernelLin d) X

theorem kernel_sub (d : Page) (X Y : d.Op I J) :
    kernel d (X - Y) = kernel d X - kernel d Y := map_sub (kernelLin d) X Y

theorem kernel_smul (d : Page) (r : ℂ) (X : d.Op I J) :
    kernel d (r • X) = r • kernel d X := map_smul (kernelLin d) r X

theorem kernel_sum {α : Type} (d : Page) (t : Finset α) (X : α → d.Op I J) :
    kernel d (∑ i ∈ t, X i) = ∑ i ∈ t, kernel d (X i) := map_sum (kernelLin d) X t

theorem kernel_cell (d : Page) (X : d.Op I J) (j : J) (i : I) (x y j' i') :
    kernel d (X.cell j i) x y j' i' = kernel d X x y j i := by
  simp only [kernel, Matrix.of_apply, Modes.fn_def]
  rfl

def kernelOpLin (d : Page) : (d.M → d.M → Matrix J I ℂ) →ₗ[ℂ] d.Op I J where
  toFun := kernelOp d
  map_add' A B := by
    refine MatOp.ext fun q p => ?_
    simp only [MatOp.add_get, kernelOp, Pi.add_apply, Matrix.add_apply,
      map_add, ← Pi.add_def]
  map_smul' r A := by
    refine MatOp.ext fun q p => ?_
    have h (s z : ℂ) : conj (s • z) = conj s • conj z := map_mul ..
    simp only [RingHom.id_apply, MatOp.smul_get, kernelOp, Pi.smul_apply, Matrix.smul_apply,
      h, map_smul, ← Pi.smul_def, starRingEnd_self_apply]

namespace RegularKernel
variable {d : Page} {X Y : d.Op I J}

theorem zero : RegularKernel d (0 : d.Op I J) where
  cont := by rw [kernel_zero]; exact continuous_const
  eq := by rw [kernel_zero]; exact map_zero (kernelOpLin d)

theorem add (h : RegularKernel d X) (g : RegularKernel d Y) :
    RegularKernel d (X + Y) where
  cont := by rw [kernel_add]; exact h.cont.add g.cont
  eq := by
    rw [kernel_add]
    exact (map_add (kernelOpLin d) _ _).trans (congrArg₂ (· + ·) h.eq g.eq)

theorem smul (h : RegularKernel d X) (r : ℂ) : RegularKernel d (r • X) where
  cont := by rw [kernel_smul]; exact h.cont.const_smul r
  eq := by
    rw [kernel_smul]
    exact (map_smul (kernelOpLin d) _ _).trans (congrArg (r • ·) h.eq)

theorem neg (h : RegularKernel d X) : RegularKernel d (-X) := by
  simpa only [neg_smul, one_smul] using h.smul (-1)

theorem sub (h : RegularKernel d X) (g : RegularKernel d Y) :
    RegularKernel d (X - Y) := by rw [sub_eq_add_neg]; exact h.add g.neg

theorem sum {α : Type} {t : Finset α} {X : α → d.Op I J}
    (h : ∀ i ∈ t, RegularKernel d (X i)) : RegularKernel d (∑ i ∈ t, X i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end RegularKernel

theorem regularKernel_iff_cell (d : Page) (X : d.Op I J) :
    RegularKernel d X ↔ ∀ j i, RegularKernel d (X.cell j i) := by
  have eq (k l : d.Idx) (j i) :
      (kernelOp d (kernel d (X.cell j i))).get (k,()) (l,()) =
        (kernelOp d (kernel d X)).get (k,j) (l,i) := by
    simp only [kernelOp, kernel_cell]
  constructor
  · intro h j i
    refine ⟨continuous_matrix fun _ _ => ?_, MatOp.ext ?_⟩
    · simpa only [Function.uncurry, kernel_cell] using h.cont.matrix_elem j i
    · rintro ⟨k, _⟩ ⟨l, _⟩
      rw [eq, h.eq]
      rfl
  · intro h
    refine ⟨continuous_matrix fun j i => ?_, MatOp.ext ?_⟩
    · simpa only [Function.uncurry, kernel_cell] using (h j i).cont.matrix_elem () ()
    · rintro ⟨k, j⟩ ⟨l, i⟩
      rw [← eq, (h j i).eq]
      rfl

end Linear

/-- Mild decay in the frequency variable (at full frequency). -/
structure CellDecay [Period] [Fintype I] [Fintype J] (d : Page) (a : d.Sym I J) : Prop where
  per : d.Per a
  cont : Continuous (Function.uncurry a)
  decay : ∃ C : ℝ, ∀ x ξ, ‖a x ξ‖ ≤ C / (1 + ‖ξ‖)^5

class KernelAPI.Regular : Prop where
  /-- Periodicity in the cylinder case, vacuous in the spatial case. -/
  per_iff [Period] (d : Page) {α : Type} (g : d.M → α) :
    d.Per g ↔ ∀ x y, d.cdist x y = 0 → g x = g y
  kernel_per [Period] (d : Page) {I J : Type} [Fintype I] [Fintype J] (X' : d.Op I J) :
    d.Per (kernel d X') ∧ ∀ x, d.Per (kernel d X' x)

  /-- Recovery of the kernel from a formula producing an operator. -/
  kernel_kernelOp [Period] {d : Page} {I J : Type} [Fintype I] [Fintype J]
      {K : d.M → d.M → Matrix J I ℂ} (hc : Continuous (Function.uncurry K))
      (h₁ : d.Per K) (h₂ : ∀ x, d.Per (K x)) :
    kernel d (kernelOp d K) = K
  regularKernel_kernelOp [Period] {d : Page} {I J : Type} [Fintype I] [Fintype J]
      {K : d.M → d.M → Matrix J I ℂ} (hc : Continuous (Function.uncurry K))
      (h₁ : d.Per K) (h₂ : ∀ x, d.Per (K x)) :
    RegularKernel d (kernelOp d K)

  exists_mbd [Period] {d : Page} {I J : Type} [Fintype I] [Fintype J] {X : d.Op I J}
      (h : RegularKernel d X) : ∃ C, MBd 1 1 X C
  toFn_continuous [Period] {d : Page} {I J : Type} [Fintype I] [Fintype J] {X : d.Op I J}
      {u : d.Field I} (h : RegularKernel d X) (hu : Fits 1 u) :
    Continuous (d.waves.fn (X u))

  /-- Application by integrating the kernel, pointwise (not just a.e.). -/
  eval [Period] {d : Page} {I J : Type} [Fintype I] [Fintype J] {X : d.Op I J} {u : d.Field I}
      (h : RegularKernel d X) (hu : Fits 1 u) (x : d.M) :
    d.waves.fn (X u) x = ∫ y, kernel d X x y *ᵥ d.waves.fn u y ∂d.waves.μ

  eval_rep [Period] {d : Page} {I J : Type} [Fintype I] [Fintype J] {X : d.Op I J} {u : d.Field I}
      {f : d.M → Arr I} (h : RegularKernel d X) (hu : d.Rep u f) (x : d.M) :
    d.waves.fn (X u) x = ∫ y, kernel d X x y *ᵥ f y ∂d.waves.μ

  col_eval [Period] {d : Page} {I J : Type} [Fintype I] [Fintype J] {X : d.Op I J}
      (h : RegularKernel d X) (k : d.Idx) (i : I) (x : d.M) (j : J) :
    d.waves.fn (X.col (k,i)) x j =
      ∫ y, kernel d X x y j i * d.waves.mode k y ∂d.waves.μ

  get_eq [Period] {d : Page} {I J : Type} [Fintype I] [Fintype J] {X : d.Op I J}
      (h : RegularKernel d X) (q : d.Idx × J) (r : d.Idx × I) :
    X.get q r = ∫ x, conj (d.waves.mode q.1 x) *
      (∫ y, kernel d X x y q.2 r.2 * d.waves.mode r.1 y ∂d.waves.μ) ∂d.waves.μ

  dag [Period] {d : Page} {I J : Type} [Fintype I] [Fintype J] {X : d.Op I J}
      (h : RegularKernel d X) : RegularKernel d X†

  kernel_dag [Period] {d : Page} {I J : Type} [Fintype I] [Fintype J] {X : d.Op I J}
      (h : RegularKernel d X) (x y) :
    kernel d X† x y = (kernel d X y x)ᴴ

  mul [Period] {d : Page} {I J L : Type} [Fintype I] [Fintype J] [Fintype L] {X : d.Op I J}
      {Y : d.Op L I} (h : RegularKernel d X) (g : RegularKernel d Y) : RegularKernel d (X ⊚ Y)

  kernel_mul [Period] {d : Page} {I J L : Type} [Fintype I] [Fintype J] [Fintype L] {X : d.Op I J}
      {Y : d.Op L I} (h : RegularKernel d X) (g : RegularKernel d Y) (x y) :
    kernel d (X ⊚ Y) x y = ∫ z, kernel d X x z * kernel d Y z y ∂d.waves.μ

  /-- Multiplication on the right by a continuous matrix. -/
  mul_mop [Period] {d : Page} {I J L : Type} [Fintype I] [Fintype J] [Fintype L] {X : d.Op I J}
      (h : RegularKernel d X)
      {F : d.M → Matrix I L ℂ} (hp : d.Per F) (hc : Continuous F) :
    RegularKernel d (X ⊚ d.waves.mop F)

  kernel_mul_mop [Period] {d : Page} {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
      {X : d.Op I J} (h : RegularKernel d X)
      {F : d.M → Matrix I L ℂ} (hp : d.Per F) (hc : Continuous F) (x y) :
    kernel d (X ⊚ d.waves.mop F) x y = kernel d X x y * F y

  mop_mul [Period] {d : Page} {I J L : Type} [Fintype I] [Fintype J] [Fintype L] {X : d.Op I J}
      (h : RegularKernel d X)
      {F : d.M → Matrix L J ℂ} (hp : d.Per F) (hc : Continuous F) :
    RegularKernel d (d.waves.mop F ⊚ X)

  kernel_mop_mul [Period] {d : Page} {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
      {X : d.Op I J} (h : RegularKernel d X)
      {F : d.M → Matrix L J ℂ} (hp : d.Per F) (hc : Continuous F) (x y) :
    kernel d (d.waves.mop F ⊚ X) x y = F x * kernel d X x y

  /-- A product with a merely bounded matrix multiplier in the middle. -/
  sandwich [Period] {d : Page} {I J L H : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype H]
      {X : d.Op I J} {Z : d.Op H L} (h : RegularKernel d X) (g : RegularKernel d Z)
      {F : d.M → Matrix I L ℂ} (hp : d.Per F) (hf : MemLp F ⊤ d.waves.μ) :
    RegularKernel d (X ⊚ d.waves.mop F ⊚ Z)

  kernel_sandwich [Period] {d : Page} {I J L H : Type} [Fintype I] [Fintype J] [Fintype L]
      [Fintype H] {X : d.Op I J} {Z : d.Op H L} (h : RegularKernel d X) (g : RegularKernel d Z)
      {F : d.M → Matrix I L ℂ} (hp : d.Per F) (hf : MemLp F ⊤ d.waves.μ) (x y) :
    kernel d (X ⊚ d.waves.mop F ⊚ Z) x y =
      ∫ z, kernel d X x z * F z * kernel d Z z y ∂d.waves.μ

  /-- Physical conjugation and reflection (spatial case). -/
  sbar [Period] {I J : Type} [Fintype I] [Fintype J] {T : SOp I J} (h : RegularKernel .space T) :
    RegularKernel .space (sbarMat T)

  kernel_sbar [Period] {I J : Type} [Fintype I] [Fintype J]
      {T : SOp I J} (h : RegularKernel .space T) (x y) :
    kernel .space (sbarMat T) x y = (kernel .space T x y).map conj

  reflect [Period] {I J : Type} [Fintype I] [Fintype J]
      {T : SOp I J} (h : RegularKernel .space T) (r : Reflection) :
    RegularKernel .space (sreflectOp r ⊚ T ⊚ sreflectOp r)
  kernel_reflect [Period] {I J : Type} [Fintype I] [Fintype J]
      {T : SOp I J} (h : RegularKernel .space T) (r : Reflection) (x y) :
    kernel .space (sreflectOp r ⊚ T ⊚ sreflectOp r) x y =
      kernel .space T (r.space x) (r.space y)

namespace Page
export KernelAPI.Regular (per_iff)
end Page

export KernelAPI.Regular (kernel_per kernel_kernelOp regularKernel_kernelOp)

namespace RegularKernel
export KernelAPI.Regular (exists_mbd toFn_continuous eval eval_rep col_eval get_eq dag kernel_dag
  mul kernel_mul mul_mop kernel_mul_mop mop_mul kernel_mop_mul sandwich kernel_sandwich sbar
  kernel_sbar reflect kernel_reflect)
end RegularKernel

class KernelAPI.Step : Prop where
  stepKernel_measurable [Period] {d : Page} {I J : Type} [Fintype I] [Fintype J] {X : d.Op I J}
      (h : RegularKernel d X) (p' : ℝ) :
    StronglyMeasurable (Function.uncurry (stepKernel d p' X))

  stepKernel_continuous [Period] {d : Page} {I J : Type} [Fintype I] [Fintype J] {X : d.Op I J}
      (h : RegularKernel d X) (p' : ℝ) (z : d.Vec) :
    Continuous (stepKernel d p' X · z)

  stepKernel_continuous_space [Period] {I J : Type} [Fintype I] [Fintype J]
      {T : SOp I J} (h : RegularKernel .space T) (p' : ℝ) :
    Continuous (Function.uncurry (stepKernel .space p' T))

  stepKernel_per [Period] {d : Page} {I J : Type} [Fintype I] [Fintype J] {X : d.Op I J}
      (h : RegularKernel d X) (p' : ℝ) :
    d.Per (stepKernel d p' X)

  step_rep [Period] {d : Page} {I J : Type} [Fintype I] [Fintype J] {X : d.Op I J} {u : d.Field I}
      {f : d.M → Arr I} {p : ℝ} (h : RegularKernel d X) (hu : d.Rep u f) (hp : 0 < p) (x : d.M) :
    d.waves.fn (X u) x =
      ∫ z, stepKernel d p X x z *ᵥ f (d.step (-(p⁻¹ • z)) x)

  integrable_step_rep [Period] {d : Page} {I J : Type} [Fintype I] [Fintype J] {X : d.Op I J}
      {u : d.Field I} {f : d.M → Arr I} {p : ℝ}
      (h : RegularKernel d X) (hu : d.Rep u f) (hp : 0 < p) (x : d.M) :
    Integrable (fun z => stepKernel d p X x z *ᵥ f (d.step (-(p⁻¹ • z)) x))

  /-- Representation of the spatial operator acting on fields, as an
  integral (a superposition of translations and multiplications). -/
  step_apply [Period] {I J : Type} [Fintype I] [Fintype J] {p : ℝ}
      {T : SOp I J} (h : RegularKernel .space T) {v : SField I}
      (hv : Fits 1 v) (hp : 0 < p) (q) :
    T v q = ∫ z, smatrixOp (stepKernel .space p T · z)
      (leftShift (S3.exp (-(p⁻¹ • z))) v) q

  integrable_step_apply [Period] {I J : Type} [Fintype I] [Fintype J] {p : ℝ}
      {T : SOp I J} (h : RegularKernel .space T) {v : SField I}
      (hv : Fits 1 v) (hp : 0 < p) (q) :
    Integrable (fun z => smatrixOp (stepKernel .space p T · z)
      (leftShift (S3.exp (-(p⁻¹ • z))) v) q)

namespace RegularKernel
export KernelAPI.Step (stepKernel_measurable stepKernel_continuous stepKernel_continuous_space
  stepKernel_per step_rep integrable_step_rep step_apply integrable_step_apply)
end RegularKernel

class KernelAPI.Cell : Prop where
  /-- Implant a torus left quantization in a single chart.
  We give its exact kernel. -/
  kernel_implant [Period] {d : Page} {I J : Type} [Fintype I] [Fintype J]
      (s : d.Chart) {g h χ : d.Vec → ℝ} {a : d.Sym I J}
      (hg : InCube g) (hh : InCube h) (hχ : InCube χ)
      (cg : Continuous g) (ch : Continuous h) (cχ : Continuous χ)
      (ha : CellDecay d a) :
    let T := d.implant s g h (torLeft (d.toTor s χ a))
    RegularKernel d T ∧ kernel d T = cellKernel d s (g * χ) h a

  /-- The series in `cellKernel` converges. -/
  summable [Period] {d : Page} {I J : Type} [Fintype I] [Fintype J]
      (s : d.Chart) {a : d.Sym I J} (ha : CellDecay d a)
      (x : d.M) (u z : d.Vec) :
    Summable (fun k => osc k z • a x (d.freq s u *ᵥ freq k))

export KernelAPI.Cell (kernel_implant)

namespace CellDecay
export KernelAPI.Cell (summable)
end CellDecay

class KernelAPI.Decay : Prop where
  /-- Rapid tails at the scale p are integrable at that scale.
  Dimension d.dim is at most 4. -/
  integral_tail [HPeriod] (d : Page) {n : ℕ} {p : Hy ℝ}
      (x : Hy d.M) (hp : Ev (0 < p)) (hn : 5 ≤ n) :
    (∫ y, p ^ d.dim / (1 + p * d.cdist x y)^n ∂d.waves.μ) ≲ 1
  integrable_tail [HPeriod] (d : Page) {p : Hy ℝ} (x : Hy d.M) (hp : Ev (0 < p)) (n' : ℕ) :
    Ev (Integrable (fun y => p ^ d.dim / (1 + p * d.cdist x y)^n') d.waves.μ)

  /-- Integrate an estimate with rapid tails at two ends (convolution bound). -/
  tail_conv [HPeriod] (d : Page) {b : Budget} {n : ℕ} {A p : Hy ℝ}
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {x y : Hy d.M} {f : Hy (d.M → E)} (hp : Ev (0 < p)) (hn : 5 ≤ n)
      (hf : ∀ z : Hy d.M, ‖f z‖ ≲[b]
        A * (p ^ d.dim / (1 + p * d.cdist x z)^n) *
          (p ^ d.dim / (1 + p * d.cdist z y)^n)) :
    ‖∫ z, f z ∂d.waves.μ‖ ≲[b] A * p ^ d.dim / (1 + p * d.cdist x y)^n

  mono [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {n : ℕ}
      {A B p : Hy ℝ} {X : Hy (d.Op I J)}
      (h : Swift d b A p n X) (hA : A ≲[b] B) : Swift d b B p n X
  mono_budget [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b b' : Budget} {n : ℕ}
      {A p : Hy ℝ} {X : Hy (d.Op I J)} (h : Swift d b A p n X) (hb : b ≤ b') : Swift d b' A p n X
  congr [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {n : ℕ}
      {A p : Hy ℝ} {X X' : Hy (d.Op I J)}
      (h : Swift d b A p n X) (he : Ev (X = X')) : Swift d b A p n X'
  lower [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {n m : ℕ}
      {A p : Hy ℝ} {X : Hy (d.Op I J)}
      (h : Swift d b A p n X) (hp : Ev (0 < p)) (hn : m ≤ n) : Swift d b A p m X
  rescale [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {n : ℕ}
      {A p q : Hy ℝ} {X : Hy (d.Op I J)}
      (h : Swift d b A p n X) (hp : Ev (0 < p)) (hq : Ev (0 < q)) (hpq : p ≐[b] q) :
    Swift d b A q n X

  zero [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {n : ℕ} {A p : Hy ℝ} :
    Swift (I := I) (J := J) d b A p n 0
  add [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {n : ℕ} {A p : Hy ℝ}
      {X X' : Hy (d.Op I J)}
      (h : Swift d b A p n X) (g : Swift d b A p n X') : Swift d b A p n (X + X')
  neg [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {n : ℕ} {A p : Hy ℝ}
      {X : Hy (d.Op I J)} (h : Swift d b A p n X) : Swift d b A p n (-X)
  sub [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {n : ℕ} {A p : Hy ℝ}
      {X X' : Hy (d.Op I J)}
      (h : Swift d b A p n X) (g : Swift d b A p n X') : Swift d b A p n (X - X')
  smul [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {n : ℕ}
      {A B p : Hy ℝ} {X : Hy (d.Op I J)} (h : Swift d b A p n X) {c : Hy ℂ} (hc : ‖c‖ ≲[b] B) :
    Swift d b (B * A) p n (c • X)

  dag [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {n : ℕ} {A p : Hy ℝ}
      {X : Hy (d.Op I J)} (h : Swift d b A p n X) : Swift d b A p n X†

  mul [HPeriod] {d : Page} {I J L : Type} [Fintype I] [Fintype J] [Fintype L] {b : Budget} {n : ℕ}
      {A B p : Hy ℝ} {X : Hy (d.Op I J)} {Y : Hy (d.Op L I)}
      (h : Swift d b A p n X) (g : Swift d b B p n Y)
      (hp : Ev (0 < p)) (hn : 5 ≤ n) :
    Swift d b (A * B) p n (X ⊚ Y)

  /-- Commutator with scalar multiplication: gain 1/p. -/
  comm_scalar [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {n : ℕ}
      {A B p : Hy ℝ} {X : Hy (d.Op I J)}
      (h : Swift d b A p (n+1) X) {f : Hy (d.M → ℂ)} (hp : Ev (0 < p))
      (hf : ∀ x y : Hy d.M, ‖f x - f y‖ ≲[b] B * d.cdist x y) :
    Swift d b (A * (B / p)) p n (d.waves.sop f ⊚ X - X ⊚ d.waves.sop f)

  /-- L² bound. -/
  omb [HPeriod] {d : Page} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {n : ℕ} {A p : Hy ℝ}
      {X : Hy (d.Op I J)} (h : Swift d b A p n X) (hp : Ev (0 < p)) (hn : 5 ≤ n) :
    OMB b 1 1 X A

namespace Page
export KernelAPI.Decay (integral_tail integrable_tail tail_conv)
end Page

namespace Swift
export KernelAPI.Decay (mono mono_budget congr lower rescale zero add neg sub smul dag mul
  comm_scalar omb)
end Swift

class KernelAPI : Prop where
  regular : KernelAPI.Regular
  step : KernelAPI.Step
  cell : KernelAPI.Cell
  decay : KernelAPI.Decay

attribute [instance] KernelAPI.regular KernelAPI.step KernelAPI.cell KernelAPI.decay

namespace Swift

@[charge_adjust]
theorem adjust [KernelAPI.Decay] [HPeriod] {d : Page} [Fintype I] [Fintype J]
    {b : Budget} {n m : ℕ} {A B p : Hy ℝ} {X : Hy (d.Op I J)}
    (h : Swift d b A p n X) (hp : Ev (0 < p)) (hA : A ≲[b] B) (hn : m ≤ n) :
    Swift d b B p m X :=
  (h.mono hA).lower hp hn

attribute [charge_rule] zero add neg sub smul dag
attribute [charge_rule low] mul

end Swift

namespace RegularKernel
attribute [charge_rule] zero add neg sub sum smul dag sbar reflect
attribute [charge_rule low] mul
end RegularKernel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
