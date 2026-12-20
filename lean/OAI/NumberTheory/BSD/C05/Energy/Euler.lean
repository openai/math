module
public import OAI.NumberTheory.BSD.C04.Herm.Norm
public import OAI.NumberTheory.BSD.C05.Energy.MatrixDegree

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.Paints

open Topology Filter
open scoped Matrix

/-! ## Topology and constructor -/

section CLM

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Bilinear map on finite-dimensional spaces as continuous bilinear. -/
def toCLM₂ (f : E →ₗ[ℝ] F →ₗ[ℝ] G) : E →L[ℝ] F →L[ℝ] G :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp f)

@[simp]
theorem toCLM₂_apply (f : E →ₗ[ℝ] F →ₗ[ℝ] G) (x y) :
    toCLM₂ f x y = f x y := rfl

theorem continuous_bilin (B : E →ₗ[ℝ] F →ₗ[ℝ] G) {T : Type*} [TopologicalSpace T]
    {f : T → E} {g : T → F} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => B (f t) (g t)) :=
  ((toCLM₂ B).continuous.comp hf).clm_apply hg

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem tendsto_clm_apply {α : Type*} {l : Filter α} {e : α → E →L[ℝ] F} {e' : E →L[ℝ] F}
    {x : α → E} {x' : E} (he : Tendsto e l (𝓝 e')) (hx : Tendsto x l (𝓝 x')) :
    Tendsto (fun i => e i (x i)) l (𝓝 (e' x')) := by
  have h : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (h.tendsto _).comp (he.prodMk_nhds hx)

end CLM

section
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous bilinear form (symmetry not built in). -/
def Biform := E →L[ℝ] E →L[ℝ] ℝ

namespace Biform

-- This type synonym avoids the expense of doubly nested operator spaces
-- at each use site.

instance : NormedAddCommGroup (Biform E) :=
  inferInstanceAs (NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))

instance : NormedSpace ℝ (Biform E) :=
  inferInstanceAs (NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ))

instance [FiniteDimensional ℝ E] : FiniteDimensional ℝ (Biform E) :=
  inferInstanceAs (FiniteDimensional ℝ (E →L[ℝ] E →L[ℝ] ℝ))

instance : MeasurableSpace (Biform E) := borel _
instance : BorelSpace (Biform E) := ⟨rfl⟩

variable {E} (e f : Biform E) (X Y Z : E)

/-- Euler form as continuous bilinear map. -/
def clm : E →L[ℝ] E →L[ℝ] ℝ := e

/-- Evaluate on test pair. -/
def run : ℝ := e.clm X Y

instance : CoeFun (Biform E) (fun _ => E → E → ℝ) := ⟨run⟩

@[simp] theorem clm_apply : e.clm X Y = e X Y := rfl

@[ext]
theorem ext {e f : Biform E} (h : ∀ X Y, e X Y = f X Y) : e = f := by
  change e.clm = f.clm
  ext X Y
  exact h X Y

theorem abs_le : |e X Y| ≤ ‖e‖ * ‖X‖ * ‖Y‖ :=
  e.clm.le_opNorm₂ X Y

theorem continuous_clm : Continuous (clm (E := E)) := continuous_id

@[fun_prop]
theorem continuous {T : Type*} [TopologicalSpace T] {f : T → Biform E} {x y : T → E}
    (hf : Continuous f) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => f t (x t) (y t)) :=
  ((continuous_clm.comp hf).clm_apply hx).clm_apply hy

theorem tendsto {α : Type*} {l : Filter α} {f : α → Biform E} {e} {x y : α → E} {X Y}
    (hf : Tendsto f l (𝓝 e)) (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y)) :
    Tendsto (fun i => f i (x i) (y i)) l (𝓝 (e X Y)) :=
  tendsto_clm_apply (tendsto_clm_apply ((continuous_clm.tendsto _).comp hf) hx) hy

/-- CLM varying right argument. -/
def right : E →L[ℝ] ℝ := e.clm X

/-- CLM varying left argument. -/
def left : E →L[ℝ] ℝ := e.clm.flip Y

/-- CLM evaluating at a fixed pair. -/
def atPair : Biform E →L[ℝ] ℝ where
  toFun g := g X Y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous continuous_id' continuous_const continuous_const

@[simp] theorem right_apply : e.right X Y = e X Y := rfl
@[simp] theorem left_apply : e.left Y X = e X Y := rfl
@[simp] theorem atPair_apply : atPair X Y e = e X Y := rfl

variable (r : ℝ)

@[simp] theorem add_apply : (e+f) X Y = e X Y + f X Y := rfl
@[simp] theorem zero_apply : (0 : Biform E) X Y = 0 := rfl
@[simp] theorem smul_apply : (r • e) X Y = r * e X Y := rfl
@[simp] theorem sub_apply : (e-f) X Y = e X Y - f X Y := rfl
@[simp] theorem neg_apply : (-e) X Y = -e X Y := rfl

@[simp] theorem add_left : e (X+Y) Z = e X Z + e Y Z := map_add (e.left Z) X Y
@[simp] theorem add_right : e X (Y+Z) = e X Y + e X Z := map_add (e.right X) Y Z

@[simp] theorem smul_left : e (r • X) Y = r * e X Y := map_smul (e.left Y) r X
@[simp] theorem smul_right : e X (r • Y) = r * e X Y := map_smul (e.right X) r Y

@[simp] theorem zero_left : e 0 Y = 0 := map_zero (e.left Y)
@[simp] theorem zero_right : e X 0 = 0 := map_zero (e.right X)

@[simp] theorem neg_left : e (-X) Y = -e X Y := map_neg (e.left Y) X
@[simp] theorem neg_right : e X (-Y) = -e X Y := map_neg (e.right X) Y

@[simp] theorem sub_left : e (X-Y) Z = e X Z - e Y Z := map_sub (e.left Z) X Y
@[simp] theorem sub_right : e X (Y-Z) = e X Y - e X Z := map_sub (e.right X) Y Z

variable {ι : Type*} (s : Finset ι) (v : ι → E)

theorem sum_apply (g : ι → Biform E) : (∑ i ∈ s, g i) X Y = ∑ i ∈ s, g i X Y :=
  map_sum (atPair X Y) g s

theorem sum_left : e (∑ i ∈ s, v i) Y = ∑ i ∈ s, e (v i) Y :=
  map_sum (e.left Y) v s

theorem sum_right : e X (∑ i ∈ s, v i) = ∑ i ∈ s, e X (v i) :=
  map_sum (e.right X) v s

variable [FiniteDimensional ℝ E]

/-- On a finite-dimensional space, continuity is automatic. -/
def ofLinear (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Biform E :=
  toCLM₂ B

@[simp]
theorem ofLinear_apply (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : ofLinear B X Y = B X Y := rfl

end Biform
end

/- Cache instances to aid nested instance search on swatches.
Without these, the normed-additive instances for doubly-nested
ContinuousLinearMap on Swatch can fail to synthesize (higher-order defeq issue
at the dependent function type inside Swatch). -/
section
variable {ι : Type}
scoped instance : TopologicalSpace (Herm ι ℝ) := inferInstance
scoped instance : AddCommMonoid (Herm ι ℝ) := inferInstance
scoped instance : AddCommGroup (Herm ι ℝ) := inferInstance
scoped instance : Module ℝ (Herm ι ℝ) := inferInstance
variable [Finite ι]
scoped instance : SeminormedAddCommGroup (Herm ι ℝ) := inferInstance
scoped instance : NormedAddCommGroup (Herm ι ℝ) := inferInstance
scoped instance : NormedSpace ℝ (Herm ι ℝ) := inferInstance
end

namespace Paint

variable (P : Paint)

-- Smaller terms in instance arguments of Biform for Euler.
abbrev swatchN : NormedAddCommGroup P.Swatch := inferInstance

abbrev swatchS : @NormedSpace ℝ P.Swatch _ P.swatchN.toSeminormedAddCommGroup :=
  inferInstance

/-- Bilinear form on swatches. -/
abbrev Euler := @Biform P.Swatch P.swatchN P.swatchS

/-- Constructor of Euler forms, from bilinearity. -/
def euler (f : P.Swatch → P.Swatch → ℝ)
    (h1 : ∀ x y z, f (x+y) z = f x z + f y z)
    (h2 : ∀ (r : ℝ) x y, f (r • x) y = r * f x y)
    (h3 : ∀ x y z, f x (y+z) = f x y + f x z)
    (h4 : ∀ (r : ℝ) x y, f x (r • y) = r * f x y) :
    P.Euler :=
  Biform.ofLinear (LinearMap.mk₂ ℝ f h1 h2 h3 h4)

@[simp]
theorem euler_apply (f h1 h2 h3 h4) (x y : P.Swatch) :
    P.euler f h1 h2 h3 h4 x y = f x y := rfl

variable (X Y : P.Swatch)

/-- Dot pairing as Euler form. -/
def dotL : P.Euler := Biform.ofLinear P.dotB

@[simp]
theorem dotL_apply : P.dotL X Y = X ⬝ₘ Y := rfl

theorem abs_dot_le : |X ⬝ₘ Y| ≤ ‖P.dotL‖ * ‖X‖ * ‖Y‖ :=
  P.dotL.abs_le X Y

/-- Mixed probe as continuous bilinear form. -/
def mixL (i : P.I) : (P.axis i → ℝ) →L[ℝ] (P.axis i → ℝ) →L[ℝ] P.Swatch :=
  toCLM₂ (P.mixB i)

@[simp]
theorem mixL_apply (i x y) : P.mixL i x y = P.mix i x y := rfl

section Continuity
variable {T : Type*}

theorem tendsto_dot {l : Filter T} {f g : T → P.Swatch} {a b}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun t => f t ⬝ₘ g t) l (𝓝 (a ⬝ₘ b)) :=
  Biform.tendsto (f := fun _ => P.dotL) tendsto_const_nhds hf hg

variable [TopologicalSpace T]

@[fun_prop]
theorem continuous_dot {f g : T → P.Swatch} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => f t ⬝ₘ g t) :=
  Biform.continuous (f := fun _ => P.dotL) continuous_const hf hg

@[fun_prop]
theorem continuous_mix (i) {x y : T → P.axis i → ℝ} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => P.mix i (x t) (y t)) :=
  ((P.mixL i).continuous.comp hx).clm_apply hy

end Continuity

@[fun_prop]
theorem continuous_probe (i) : Continuous (P.probe i) := by
  simpa using P.continuous_mix i continuous_id' continuous_id'

end Paint
end OAI.NumberTheory.BSD.Paints
