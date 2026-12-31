module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFBasic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel

-- internal

/-!
# Quantitative graph calculus (ESplice.5)

We use the seam grid variant. The FIO synthesizes **tile-wise** vector
coefficients at the incoming side into fields at the outgoing side. Its
columns are oscillatory packets given by a single mixed phase. They each
have a principal transport matrix, frozen per packet. Sharp norm control
and a microlocal right inverse require *no* frequency derivatives of the
columns' amplitudes.

This file sets conventions.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO

set_option autoImplicit false

open MeasureTheory
open scoped ComplexConjugate

section Integral
variable {α F : Type} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem integralLin_ex (μ : Measure α) :
    ∃ L : (α → F) →ₗ[ℂ] F, ∀ f : α → F, Integrable f μ → L f = ∫ x, f x ∂μ := /-impl-/
  Hamel.exists_integral ℂ μ

/-- Arbitrary algebraic linear extension from integrable fields. -/
def integralLin (μ : Measure α) : (α → F) →ₗ[ℂ] F := (integralLin_ex μ).choose

theorem integralLin_eq {μ : Measure α} {f : α → F} (hf : Integrable f μ) :
    integralLin μ f = ∫ x, f x ∂μ :=
  (integralLin_ex μ).choose_spec f hf

end Integral

open scoped Accelerate FastAdditive

abbrev Y := X 3
abbrev Phase := Y × Y

/-- A mixed-phase patch, seam tile grid, and set of active tiles. Normalized
phase `φ (y, p)` has arguments output position `y`, input frequency `M • p`.
`D` is a core; graph geometry is required on a power collar of it. -/
structure Chart where
  M : ℝ
  φ : Phase → ℝ
  D : Set Phase
  grid : Grid 3
  tiles : Finset grid.Idx

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Normalized L² size; same normalization as the torus but integrated
on the whole space. -/
def Ltwo (u : Y → E) : ℝ := √(Torus.cvol 3 * ∫ y, ‖u y‖ ^ 2)

namespace Chart
variable (C : Chart)

abbrev Tile := C.grid.Idx

/-- Input anchor. -/
def left (q : Phase) : Phase :=
  (fun i => pd (.inr i) C.φ q, q.2)

/-- Output anchor. -/
def right (q : Phase) : Phase :=
  (q.1, fun i => pd (.inl i) C.φ q)

def hess (q : Phase) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => pd (.inr j) (pd (.inl i) C.φ) q

/-- Normalized input frequency (multiply by `M` for true frequency). -/
def p (t : C.Tile) : Y := C.M⁻¹ • Torus.lat t.2

def center (t : C.Tile) : Phase := (C.grid.center t.1, C.p t)

def osc (q : Phase) : ℂ := Complex.exp (Complex.I * ↑(C.M * C.φ q))

/-- Half-density times spatial cutoff of input tile. -/
def weight (c : C.grid.Cell) (q : Phase) : ℝ :=
  √|(C.hess q).det| * C.grid.bump c (C.left q).1

variable (E F) in
/-- Columns include the oscillatory factor. Only values on `C.tiles` are used. -/
abbrev Cols := C.Tile → Y → E →L[ℂ] F

/-- Demodulated amplitude. -/
def amp (A : C.Cols E F) (t : C.Tile) (y : Y) : E →L[ℂ] F :=
  conj (C.osc (y, C.p t)) • A t y

def size (v : C.Tile → E) : ℝ := √(∑ t ∈ C.tiles, ‖v t‖ ^ 2)

def synth (A : C.Cols E F) : (C.Tile → E) →ₗ[ℂ] (Y → F) where
  toFun v y := ∑ t ∈ C.tiles, A t y (v t)
  map_add' v w := funext fun _ => by simp [Finset.sum_add_distrib]
  map_smul' c v := funext fun _ => by simp [Finset.smul_sum]

/-- Adjoint (on nice columns/data). -/
def test [CompleteSpace E] [CompleteSpace F] (A : C.Cols E F) :
    (Y → F) →ₗ[ℂ] (C.Tile → E) := by
  classical
  exact LinearMap.pi fun t => if t ∈ C.tiles then
    (Torus.cvol 3 : ℂ) • (integralLin volume ∘ₗ LinearMap.pi fun y =>
      (A t y).adjoint.toLinearMap ∘ₗ LinearMap.proj y)
    else 0

/-- Correct a principal right inverse by iteration. -/
def solve [CompleteSpace F] (A : C.Cols E F) (b : C.Tile → F →L[ℂ] E) :
    (Y → F) →ₗ[ℂ] (C.Tile → E) :=
  let B : C.Cols F F := fun t y => (A t y).comp (b t)
  let R : Module.End ℂ (Y → F) := LinearMap.id - C.synth B ∘ₗ C.test B
  let G : Module.End ℂ (Y → F) := ∑ j ∈ Finset.range ⌊Real.log C.M⌋₊, R ^ j
  (LinearMap.pi fun t => (b t).toLinearMap ∘ₗ LinearMap.proj t) ∘ₗ
    C.test B ∘ₗ G

end Chart

/-- Asymptotic parameters and sequence of mixed-phase charts.
Frequency is `K^(x+o(1))`; mesh width `K^(-m+o(1))`. -/
structure Setup where
  K : Scale
  x : ℝ
  m : ℝ
  C : ℋ Chart

namespace Setup
variable (P : Setup)

def Close {X : Type} [NormedAddCommGroup X] (a b : ℋ X) : Prop :=
  P.K.Bd (-P.m) (a - b)

def Collar (q : ℋ Phase) : Prop :=
  ∃ q' : ℋ Phase, Ev (q' ∈ P.C.D) ∧ P.K.Bd (-P.m / 2) (q - q')

/-- Tile at a point of the graph (up to close changes). -/
def At (t : ℋ P.C.Tile) (q : ℋ Phase) : Prop :=
  Ev (q ∈ P.C.D) ∧ P.Close (P.C.left q) (P.C.center t)

/-- Tile-to-phase relation, stable under close changes. -/
def Rel (t : ℋ P.C.Tile) (z : ℋ Phase) : Prop :=
  ∃ q : ℋ Phase, P.At t q ∧ P.Close (P.C.right q) z

/-- Symbol estimates and geometric hypotheses on the mixed phase. In
particular, `left` and `right` each invert (on their range) with subpower
Lipschitz cost. The collar has radius of order `K^(-m/2)`, to work
around the edges without spending the full symbol resolution. -/
structure Good : Prop where
  m_pos : 0 < P.m
  gap : 1000 * P.m ≤ P.x
  M_pos : Ev (0 < P.C.M)
  M_mag : P.K.Mag P.x P.C.M
  grid_mag (i : Fin 3) : P.K.Mag P.m (Nat.cast (R := ℝ) (P.C.grid.N i))
  bounded {q : ℋ Phase} : P.Collar q → P.K.Bd 0 q
  regular {q : ℋ Phase} : P.Collar q → UCAt ⊤ P.C.φ q
  derivatives {q : ℋ Phase} (h : P.Collar q) (w : List (Fin 3 ⊕ Fin 3)) :
    P.K.Bd (P.m * ↑(w.length - 2 : ℕ)) (pds w P.C.φ q)
  cube {q : ℋ Phase} : P.Collar q → Ev (‖(P.C.left q).1‖ ≤ 3)
  det {q : ℋ Phase} : P.Collar q → P.K.Lo 0 (P.C.hess q).det
  twist_left {q q' : ℋ Phase} : P.Collar q → P.Collar q' →
    P.K.g.Dom (q - q') ‖P.C.left q - P.C.left q'‖
  twist_right {q q' : ℋ Phase} : P.Collar q → P.Collar q' →
    P.K.g.Dom (q - q') ‖P.C.right q - P.C.right q'‖
  active {t : ℋ P.C.Tile} : Ev (t ∈ P.C.tiles) → ∃ q : ℋ Phase, P.At t q

/-- Column localization and regularity; also useful for lower-cost statements
without an explicit principal coefficient. -/
structure Wave (A : ℋ (P.C.Cols E F)) : Prop where
  support {t : ℋ P.C.Tile} {q : ℋ Phase} {y : ℋ Y} :
    Ev (t ∈ P.C.tiles) → P.At t q → Ev (A t y ≠ 0) → P.Close y q.1
  sym : ∃ a : ℝ, ∀ t : ℋ P.C.Tile, Ev (t ∈ P.C.tiles) → ∀ y : ℋ Y,
    P.K.g.Sym ⊤ (P.C.amp A t) y (fun _ => P.K.val ^ P.m) (P.K.val ^ a)

/-- Principal coefficient `r`, error gain `c`. Only pointwise error needed. -/
structure Principal (A : ℋ (P.C.Cols E F)) (r : ℋ (P.C.Tile → E →L[ℂ] F))
    (c : ℝ) : Prop extends P.Wave A where
  c_pos : 0 < c
  c_le : c ≤ P.m
  low {t : ℋ P.C.Tile} : Ev (t ∈ P.C.tiles) → P.K.Bd 0 (r t)
  error {t : ℋ P.C.Tile} {q : ℋ Phase} {y : ℋ Y} (ht : Ev (t ∈ P.C.tiles))
      (hq : P.At t q) (hy : P.Close y q.1) :
    P.K.Bd (-c) (P.C.amp A t y - (P.C.weight t.1 (y, P.C.p t) : ℂ) • r t)

/-- Test fields. A loose polynomial bound for each derivative suffices. -/
structure Field (u : ℋ (Y → F)) : Prop where
  support {y : ℋ Y} : Ev (u y ≠ 0) → P.K.Bd 0 y
  regular (y : ℋ Y) : UCAt ⊤ u y
  mod (w : List (Fin 3)) (y : ℋ Y) : P.K.Modt (pds w u y)

/-- Hits at square-root resolution thickened by mesh resolution. -/
def Hit (u : ℋ (Y → F)) (z : ℋ Phase) : Prop :=
  ∃ z' : ℋ Phase, P.Close z' z ∧ P.K.Hit (fun _ : Fin 3 => √(P.C.M)) u z'.1 (P.C.M • z'.2)

/-- Microsupport condition for right inversion. Every hit is in the graph
(up to close error); every related input tile is active. -/
def Full (u : ℋ (Y → F)) : Prop :=
  ∀ z : ℋ Phase, P.Hit u z →
    (∃ q : ℋ Phase, Ev (q ∈ P.C.D) ∧ P.Close (P.C.right q) z) ∧
    ∀ t : ℋ P.C.Tile, P.Rel t z → Ev (t ∈ P.C.tiles)

/-- Properties of a microlocal solution. Here `L` bounds the principal
right inverse norm and `d` is the gain in the final norm estimate. -/
structure Solution (A : ℋ (P.C.Cols E F)) (u : ℋ (Y → F))
    (v : ℋ (P.C.Tile → E)) (L : ℋ ℝ) (d : ℝ) : Prop where
  mod : P.K.Modt (P.C.size v)
  bound (n : ℝ) :
    Ev (P.C.size v ≤ (L + P.K.val ^ (-d)) * Ltwo u + P.K.val ^ (-n))
  error (w : List (Fin 3)) (y : ℋ Y) :
    P.K.Negl (pds w (P.C.synth A v - u) y)
  relation {t : ℋ P.C.Tile} :
    ¬ P.K.Negl (v t) → ∃ z : ℋ Phase, P.Hit u z ∧ P.Rel t z

end Setup

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO
