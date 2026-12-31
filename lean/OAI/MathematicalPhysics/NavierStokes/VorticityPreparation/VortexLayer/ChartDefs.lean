module

public import OAI.Analysis.VectorCalculus.Matrix
public import OAI.Analysis.Calculus.JetBounds.Definition
public import OAI.Analysis.Fourier.RectangularTorus.Definition
public import OAI.Analysis.Calculus.JointSpatial.Calculus

/-! # Flat chart for layer preparation

* Coordinates on labels for the chart. One periodic vertical
  coordinate, or longitude—the last (`2 : Fin 3`). Work with lifts.
* Chart: label-to-physical map `F`, depth `R`. To preserve volume,
  squeeze in the transverse directions like `R⁻¹` while stretching
  vertically like `R²`. See `IsChart` and `ChartBound`.
* `Chart.push` writes a label field in physical space, extends
  by zero and then periodically.
* `Chart.lonSrc`: source term for longitude correction.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set
open scoped ContDiff

namespace VorticityPreparation.VortexLayer

def ez : R3 := unitVec 2

def hor : R3 →L[ℝ] R2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, x 1]
      map_add' := by intro x y; ext i; fin_cases i <;> rfl
      map_smul' := by intro c x; ext i; fin_cases i <;> rfl }

def put (X : R2) (z : ℝ) : R3 := !₂[X 0, X 1, z]

def putCLM : R2 × ℝ →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := Function.uncurry put
      map_add' := by intro x y; ext i; fin_cases i <;> rfl
      map_smul' := by intro c x; ext i; fin_cases i <;> rfl }

def vertScale (d : ℝ) : Mat 3 3 :=
  putCLM.comp (hor.prod (d • EuclideanSpace.proj 2))

/-- Closed label box of radius `r`, vertical unit `B`, center `w`. -/
def box (w : R3) (B r : ℝ) : Set R3 :=
  {x | ‖vertScale B⁻¹ (x - w)‖ ≤ r}

/-- Vertical periodicity of a label field. -/
def ZPer {E : Type*} (ℓ : ℝ) (f : R3 → E) : Prop :=
  Function.Periodic f (ℓ • ez)

@[simp] lemma ez_0 : ez 0 = 0 := by simp [ez, unitVec]
@[simp] lemma ez_1 : ez 1 = 0 := by simp [ez, unitVec]
@[simp] lemma ez_2 : ez 2 = 1 := by simp [ez, unitVec]

@[simp] lemma hor_0 (x : R3) : hor x 0 = x 0 := rfl
@[simp] lemma hor_1 (x : R3) : hor x 1 = x 1 := rfl

@[simp] lemma put_0 (X : R2) (z : ℝ) : put X z 0 = X 0 := rfl
@[simp] lemma put_1 (X : R2) (z : ℝ) : put X z 1 = X 1 := rfl
@[simp] lemma put_2 (X : R2) (z : ℝ) : put X z 2 = z := rfl

@[simp] lemma putCLM_apply (v : R2 × ℝ) : putCLM v = put v.1 v.2 := rfl

lemma vertScale_apply (d : ℝ) (x : R3) :
    vertScale d x = put (hor x) (d * x 2) := rfl

@[simp] lemma hor_put (X : R2) (z : ℝ) : hor (put X z) = X := by
  ext i; fin_cases i <;> rfl
@[simp] lemma put_hor (x : R3) : put (hor x) (x 2) = x := by
  ext i; fin_cases i <;> rfl

/-- Horizontal periodicity (e.g. for an extension off a patch). -/
def HPer {E : Type*} (W : ℝ) (f : R3 → E) : Prop :=
  ∀ z, IsPer W fun X => f (put X z)

/-! ## Chart -/

structure Chart where
  dom : Set R3
  per : ℝ
  R : ℝ → ℝ
  F : ℝ → R3 → R3

namespace Chart
variable (c : Chart)

def Rel (x y : R3) : Prop := ∃ k : ℤ, y = x + (k * c.per) • ez

/-- Axes, volume normalized, for a unit physical increment. -/
def ax (t : ℝ) : Mat 3 3 := c.R t • vertScale ((c.R t ^ 3)⁻¹)

/-- Physical matrix, in axes coordinates. -/
def L (t : ℝ) (x : R3) : Mat 3 3 := (fderiv ℝ (c.F t) x).comp (c.ax t)

/-- Label derivative in physical direction `i`. -/
def flatPD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (i : Fin 3) (f : R3 → E) (x : R3) : E :=
  fderiv ℝ f x (c.ax t ((c.L t x).inverse (unitVec i)))

/-- A label `x` corresponds to the physical point `y` (modulo periods). -/
def LabelAt (L t : ℝ) (y x : R3) : Prop :=
  x ∈ c.dom ∧ ∃ k, y = c.F t x + perShift L k

def inside (L t : ℝ) (S : Set R3) : Set R3 :=
  {y | ∃ x ∈ S, c.LabelAt L t y x}

open Classical in
def push {E : Type*} [Zero E] (L t : ℝ) (f : R3 → E) (y : R3) : E :=
  if h : ∃ x, c.LabelAt L t y x then f h.choose else 0

/-- Closed periodic interior, compact modulo longitude shifts under `IsChart`. -/
structure Interior (S : Set R3) : Prop where
  closed : IsClosed S
  periodic : ZPer c.per (fun x => x ∈ S)
  subset : S ⊆ c.dom

/-- A label field consistent with chart equivalence, on the domain only. -/
def Descends {E : Type*} (f : R3 → E) : Prop :=
  ∀ ⦃x y⦄, x ∈ c.dom → y ∈ c.dom → c.Rel x y → f y = f x

end Chart

/-- Regularity and volume placement conditions, without bounds. -/
structure IsChart (c : Chart) (I : Set ℝ) : Prop where
  per_pos : 0 < c.per
  dom_open : IsOpen c.dom
  dom_periodic : ZPer c.per (fun x => x ∈ c.dom)
  dom_bdd : ∃ r : ℝ, ∀ x ∈ c.dom, ‖hor x‖ ≤ r
  R_one : ∀ t ∈ I, 1 ≤ c.R t
  R_cont : ContinuousOn c.R I
  smooth : SpatialContDiffOn ∞ c.F (I ×ˢ c.dom)
  vol : ∀ t ∈ I, ∀ x ∈ c.dom, (fderiv ℝ (c.F t) x).det = 1
  eqv : ∀ t ∈ I, ∀ x ∈ c.dom, ∀ y ∈ c.dom,
    (c.F t x = c.F t y ↔ c.Rel x y)

/-- The chart fits strictly inside a physical period cell. -/
structure ChartFits (c : Chart) (I : Set ℝ) (L : ℝ) : Prop extends IsChart c I where
  pos : 0 < L
  small : ∀ t ∈ I, ∀ x ∈ c.dom, ‖c.F t x‖ ≤ L / 10

/-- Bounds in physical axes units, including position bound in physical space. -/
structure ChartBound (c : Chart) (I : Set ℝ) (K : ℝ) : Prop extends IsChart c I where
  one : 1 ≤ K
  gev : ∀ t ∈ I, ∀ x ∈ c.dom, ∀ k : ℕ,
    JetBoundAt k 2 K⁻¹ (fun y => c.F t (x + c.ax t y)) 0 K

/-- Forcing for the scalar longitude correction. This is
`ν Δ z - b ⋅ ∇ z` in physical space, at the point given by its flat label; `z` denotes
the (locally defined) longitude of a physical point in the reference chart. -/
def Chart.lonSrc (c : Chart) (t ν : ℝ) (b : R3 → R3) (x : R3) : ℝ :=
  let li := fun y => (c.L t y).inverse
  let d := ∑ i : Fin 3, c.flatPD t i (fun y => li y (unitVec i)) x
  (c.R t ^ 2)⁻¹ * (ν • d - li x (b (c.F t x))) 2

end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
