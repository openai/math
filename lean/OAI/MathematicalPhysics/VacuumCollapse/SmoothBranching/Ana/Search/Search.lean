module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.LaunchSliceData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.Order

/-!
# Candidates for effective compactness on the inner cylinder

Variant of Im3. We will effectively search on a cylinder for the red
trajectory, metric, and screen-transfer tableau _jointly_. No arbitrary reals
as advice, just finite constants including a rational in the strict
gap of Jacobi exponents.

This file gives the conditions we impose on a candidate, at the semantic
(not coded) level. `Weak` has the conditions we'll use for identification
in M; `Strong` those to ask of the actual geometry,
a bit stronger for the effective compactness argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Search

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

open Set Real
open scoped Matrix Matrix.Norms.Elementwise ContDiff

/-- Open cylinder (negative-time margin δ). -/
def cyl (δ : ℝ) : Set (V 4) := {x | -δ < x 0 ∧ rad (sp x) < 0.126}

/-- Remaining affine parameter at log clock q ≥ 0 (L = total lifetime).
Future direction is increasing q but *decreasing* remaining parameter. -/
def rem (L q : ℝ) : ℝ := L * Real.exp (-q)

abbrev G := V 4 → Mat 4 4
abbrev Table := Bool → Fin 2 → V 4 × V 4

/-- Position, velocity (future affine tangent), and four Jacobi pairs. -/
abbrev State := (V 4 × V 4) × Table

/-- Initialize with a screen basis E. The columns test initial value and
initial derivative separately, in that order. -/
def start (E : Fin 2 → V 4) : Table
  | false, i => (E i, 0)
  | true, i => (0, E i)

def columnResult (g : G) (p v : V 4) (y : V 4 × V 4) : V 4 × V 4 :=
  (y.2 - Coord.christApply g p v y.1,
   Coord.riemannOp g p v v y.1 - Coord.christApply g p v y.2)

/-- Right hand side of geodesic and Jacobi system in future affine time. -/
def rhs (g : G) (u : State) : State :=
  let p := u.1.1
  let v := u.1.2
  ((v, -Coord.christApply g p v v),
    fun b i => columnResult g p v (u.2 b i))

def ball : Set (Bool → V 2) :=
  {a | (∑ b, a b ⬝ᵥ a b) ≤ 1}

def applyTable (w : Table) (a : Bool → V 2) : V 4 × V 4 :=
  ∑ b, ∑ i, (a b i) • (w b i)

def columnSize (g : Mat 4 4) (s : ℝ) (y : V 4 × V 4) : ℝ :=
  √(bil g y.1 y.1 + s^2 * bil g y.2 y.2)

/-- Operator norm of screen transfer (output derivative scaled by s). -/
def tableNorm (g : Mat 4 4) (s : ℝ) (w : Table) : ℝ :=
  sSup ((columnSize g s ∘ applyTable w) '' ball)

/-- Nondegeneracy tests. Spatial nonnegativity will in fact be definite. -/
structure SliceTest (m : Mat 4 4) (b : ℝ) : Prop where
  symm : m.IsSymm
  det : b ≤ |m.det|
  inv : b ≤ -(m⁻¹ 0 0)
  nonneg : ∀ v : V 3, 0 ≤ bil m (tx 0 v) (tx 0 v)

def expo (C t : ℝ) := Real.exp (C * (1 + |t|))

structure Cand where
  g : G
  L : ℝ
  E : Fin 2 → V 4
  u : ℝ → State

namespace Cand

variable (c : Cand)

def p (q : ℝ) : V 4 := (c.u q).1.1
def v (q : ℝ) : V 4 := (c.u q).1.2

def du (q : ℝ) : State :=
  rem c.L q • rhs c.g (c.u q)

def base : V 3 := sp (c.p 0)

/-- Initial direction as unit vector in data coordinates. -/
def dir : V 3 := sp (c.v 0 - sliceNormal (c.g (c.p 0)))

def value (q : ℝ) : ℝ :=
  tableNorm (c.g (c.p q)) (rem c.L q) (c.u q).2

end Cand

/-- Common conditions. j is the threshold exponent for tests.
Throughout, δ>0 and C>1. -/
structure Weak (d : Data) (δ j C : ℝ) (c : Cand) : Prop where
  reg : ∀ x ∈ cyl δ, ContDiffAt ℝ 40 c.g x
  test : ∀ x ∈ cyl δ, SliceTest (c.g x) ((expo C (x 0))⁻¹)
  out : ∀ x ∈ cyl δ, 0 < x 0 → 0.125 < rad (sp x) →
    ∀ v : V 4, bil (c.g x) v v < 0 → 0 < v 0 →
      v 0 ≤ 1000000 * (sp x ⬝ᵥ sp v)
  vac : ∀ x ∈ cyl δ, Coord.ricci c.g x = 0
  data : ∀ x : V 3, rad x < 0.126 → Coord.sliceData c.g 0 x = d x
  Lb : C⁻¹ ≤ c.L
  seam : c.p 0 0 = 0
  clock : ∀ q : ℝ, 0 ≤ q → 0 ≤ c.p q 0
  stays : ∀ q : ℝ, 0 ≤ q → rad (sp (c.p q)) ≤ 0.125
  null : bil (c.g (c.p 0)) (c.v 0) (c.v 0) = 0
  launch : c.v 0 = sliceNormal (c.g (c.p 0)) + tx 0 c.dir
  orth : ∀ i, bil (c.g (c.p 0)) (c.v 0) (c.E i) = 0
  ortho : ∀ i k, bil (c.g (c.p 0)) (c.E i) (c.E k) = if i = k then 1 else 0
  init : (c.u 0).2 = start c.E
  ode : ∀ q : ℝ, 0 ≤ q → HasDerivWithinAt c.u (c.du q) (Ici 0) q
  decay : ∀ q : ℝ, C < q → c.value q ≤ Real.exp (j * Real.log (rem c.L q))

structure Strong (d : Data) (δ j C : ℝ) (c : Cand) : Prop extends Weak d δ j C c where
  smooth : ∀ x ∈ cyl δ, ContDiffAt ℝ 41 c.g x
  bound : ∀ x ∈ cyl δ, jnorm 41 c.g x ≤ C
  Lt : c.L ≤ C
  frame : ‖c.E‖ ≤ C
  state : ∀ q : ℝ, 0 ≤ q → ‖c.u q‖ ≤ Real.exp (expo C q)
  deriv : ∀ q : ℝ, 0 ≤ q → ‖c.du q‖ ≤ Real.exp (expo C q)

theorem SliceTest.sliced {m : Mat 4 4} {b : ℝ} (h : SliceTest m b) (hb : 0 < b) : Sliced m := by
  have hd : m.det ≠ 0 := abs_pos.mp (hb.trans_le h.det)
  have hi := neg_pos.mp (hb.trans_le h.inv)
  have ps : (sliceMetric m).PosSemidef := posSemidef_iff_bil.mpr
    ⟨h.symm.submatrix _, fun v => (bil_sliceMetric m v v).symm ▸ h.nonneg v⟩
  have hnz : (sliceMetric m).det ≠ 0 := by
    intro hz
    apply hi.ne
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_succ_eq_det_submatrix m,
      Fin.succAbove_zero, ← sliceMetric, hz, mul_zero, smul_zero]
  apply sliced_of_sliceMetric h.symm (ps.posDef_iff_det_ne_zero.mpr hnz)
    (u := m⁻¹ *ᵥ (Pi.single 0 1))
  rwa [bil_raise h.symm hd, bil_single]

theorem expo_pos (C t : ℝ) : 0 < expo C t := Real.exp_pos _

theorem isOpen_cyl (δ : ℝ) : IsOpen (cyl δ) :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt
      (continuous_rad.comp (continuous_pi fun i => continuous_apply i.succ))
      continuous_const)

theorem convex_cyl (δ : ℝ) : Convex ℝ (cyl δ) := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
  refine ⟨convex_Ioi (-δ) hx hy ha hb hab, (rad_add_le (a • sp x) (b • sp y)).trans_lt ?_⟩
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact convex_Iio (0.126:ℝ) hx' hy' ha hb hab

theorem tx_mem {δ t : ℝ} {x : V 3} (ht : -δ < t) (hx : rad x < 0.126) :
    tx t x ∈ cyl δ := ⟨ht, (sp_tx t x).symm ▸ hx⟩

namespace Weak

variable {d : Data} {δ j C : ℝ} {c : Cand} (h : Weak d δ j C c)
include h

theorem sliced {x : V 4} (hx : x ∈ cyl δ) : Sliced (c.g x) :=
  (h.test x hx).sliced (inv_pos.mpr (expo_pos _ _))

theorem p_mem (hδ : 0 < δ) {q : ℝ} (hq : 0 ≤ q) : c.p q ∈ cyl δ :=
  ⟨(neg_neg_of_pos hδ).trans_le (h.clock q hq), (h.stays q hq).trans_lt (by norm_num)⟩

end Weak

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Search
