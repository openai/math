module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Base

/-!
# Slab energy reduction, interface

In gsoft notation: m = 1/T; `a` packages Q and the full constraint;
`select` does projection to S followed by applying the formula for
I_t; `d` serves as D for the penalties and also A for the augmentation.

This module gives the criterion data and outputs, as well as explicit
formulas for passage to the fixed space, energy, and back-reaction on
the evolution equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Filter MeasureTheory Topology Ultra
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

abbrev Operator (m : ℝ) := Y m →L[ℝ] Y m
abbrev Constraint (m : ℝ) := Y m →L[ℝ] H m
abbrev Forms (m : ℝ) := Operator m × Constraint m

/-- Linear terms from forcing the equations and the constraints. -/
abbrev Load (m : ℝ) := Y m × H m

/-! ## Energy operators

Assume forms a=(Q,C) on a slice, Q symmetric, C restriction well conditioned.
We define an energy on a **fixed** space. To avoid migrations of type, use Y
itself and include an extra positive term. Our energy augmentation uses
the whole auxiliary y. The drift operator will compensate the augmentation.
-/

namespace Energy

variable {m : ℝ}

/-- Exterior restriction of C. -/
def restrict (a : Forms m) : Y m →L[ℝ] He m :=
  adj (incl m) ∘L a.2

def block (a : Forms m) : He m →L[ℝ] He m :=
  restrict a ∘L J m

/-- Right inverse for exterior constraints. -/
def restore (a : Forms m) : He m →L[ℝ] Y m :=
  J m ∘L (block a).inverse

/-- Projection onto S ∩ kernel(exterior constraint). -/
def select (a : Forms m) : Operator m :=
  (1 - restore a ∘L restrict a) ∘L project m

def penalized (d : ℝ) (a : Forms m) : Operator m :=
  a.1 + d • (penalty m + adj a.2 ∘L a.2)

def meter (m : ℝ) : Y m →L[ℝ] H m :=
  aux m ∘L project m

/-- Positive energy. -/
def total (d : ℝ) (a : Forms m) : Operator m :=
  adj (select a) ∘L (penalized d a ∘L select a) +
    (adj (1 - select a) ∘L (1 - select a)) +
    (d * m^2) • (adj (meter m) ∘L meter m)

/-- Fixed skew operator. -/
def skew (m : ℝ) : Operator m :=
  adj (project m) ∘L (symp m ∘L project m)

/-- Fixed drift (when used, its norm is O(m²)). -/
def drift (m d : ℝ) : Operator m :=
  (-(d * m^2)) • (lift m ∘L meter m)

/-- Force for the equation with positive energy:
`skew (ẋ - drift x) + total x = force`. -/
def force (d : ℝ) (a : Forms m) (b : Load m) : Y m :=
  adj (select a) (b.1 - penalized d a (restore a (adj (incl m) b.2)))

def impulse (a : Forms m) (b : Load m) (x : Y m) : He m :=
  (block a).inverse (adj (incl m) (b.2 - a.2 (project m x)))

/-- Reconstructed phase and multiplier from solution on the fixed space. -/
def motion (a : Forms m) (b : Load m) (x : Y m) : Y m :=
  project m x + J m (impulse a b x)

def multiplier (d : ℝ) (a : Forms m) (b : Load m) (x : Y m) : H m :=
  d • a.2 (motion a b x) +
    incl m (adj (restore a) (b.1 - penalized d a (motion a b x) + (x - select a x)))

end Energy

open Energy

/-- Phase residual vector, including interior penalty. Constraint penalty
is to be included via ν. -/
def defect {m : ℝ} (d : ℝ) (a : Forms m) (b : Load m) (u ud : Y m) (ν : H m) : Y m :=
  symp m ud + a.1 u + adj a.2 ν + d • penalty m u - b.1

def violation {m : ℝ} (a : Forms m) (b : Load m) (u : Y m) : He m :=
  adj (incl m) (a.2 u - b.2)

/-- Test-space generation in dual form. Control on S and on gauge
variations gives control against all phase tests. -/
def Spans (m K : ℝ) (g : Smearing → FieldPair) : Prop :=
  ∀ (v : Y m) (η : ℝ), ‖adj (project m) v‖ ≤ η →
    (∀ ξ, Test (exterior m) ξ → |⟪v, (yCore m).ι (g ξ)⟫_ℝ| ≤ η * cost m ξ) →
    m * ‖v‖ ≤ K * η

/-- Real quantitative estimates and identities. The form `a'` is
time derivative divided by m. -/
structure Stable {m : ℝ} (d K : ℝ) (a a' : Forms m) (g : Smearing → FieldPair) : Prop where
  norm_forms : ‖a‖ ≤ K
  norm_velocity : ‖a'‖ ≤ K
  norm_project : ‖project m‖ ≤ 1
  norm_incl : ‖incl m‖ ≤ 1
  norm_penalty : ‖penalty m‖ ≤ 1
  norm_symp : m * ‖symp m‖ ≤ K
  norm_J : ‖J m‖ ≤ K
  norm_meter : ‖meter m‖ ≤ K
  block_close : ‖block a - 1‖ ≤ 1/2
  symmetric : adj (total d a) = total d a
  coercive (x : Y m) : m^2 * ‖x‖^2 ≤ K * ⟪total d a x, x⟫_ℝ
  slow (x : Y m) :
    |⟪fderiv ℝ (total d) a a' x, x⟫_ℝ| ≤ K * ⟪total d a x, x⟫_ℝ
  norm_total : ‖total d a‖ ≤ K
  skew_adj : adj (skew m) = -skew m
  norm_drift : ‖drift m d‖ ≤ K * m^2
  solves (b : Load m) (x : Y m) : violation a b (motion a b x) = 0
  recovery (b : Load m) (x xd : Y m) (i : He m) :
    adj (project m) (defect d a b (motion a b x) (project m xd + J m i) (multiplier d a b x)) =
    adj (project m) (skew m (xd - drift m d x) + total d a x - force d a b)
  spans : Spans m K g

/-! ## Criteria on slices

These use the ultrapower to test uniformity (including uniformity
over times). Just the nominal and stationary geometric estimates
and a coercivity test on smooth pairs. No evolutions and no
differentiating Hilbert maps needed to verify them.
-/

open scoped Classical in
def inside2 (m : ℝ) (y : Smearing) : ℝ :=
  ltwo (fill.indicator (size2 m y))

/-- Coercivity test: if phase u and auxiliary field y nearly obey the gauge
and do not exhibit positive energy (and penalties and moments are small),
then y is small inside the fill; u is small provided y is small globally.
This version requires nothing about how y arises, other than compact support.

Only `a.1` and `a.2` on smooth tests (and the dual norm of `a.2`) enter.
This criterion can also be useful at m=0.
-/
def Fast {m : Hy ℝ} (a : Family (Forms m)) : Prop :=
  ∀ (u : Hy FieldPair) (y : Hy Smearing),
    Ev (PairTest (ball m) u) → Ev (Test {x | rad x < 3} y) →
    (‖(yCore m).ι u‖ ≲ 1) →
    (cost m y ≲ 1) →
    (penaltyRaw m u u ≺ 1) →
    (‖a.2 ((yCore m).ι u)‖ ≺ 1) →
    (ltwo (gauge m u - elliptic m y) ≺ 1) →
    (‖moments y‖ ≺ 1) →
    (max ⟪a.1 ((yCore m).ι u), (yCore m).ι u⟫_ℝ 0 ≺ 1) →
    (inside2 m y ≺ 1) ∧ ((cost m y ≺ 1) → (‖(yCore m).ι u‖ ≺ 1))

/-- Stationarity bounds in one column for a pair (phase v, multiplier h). -/
def AtRest {m : Hy ℝ} (a : Family (Forms m)) (v : Family (Y m)) (h : Family (H m)) : Prop :=
  (‖a.1 v + adj a.2 h‖ ≲ m) ∧
  (‖a.2 v‖ ≲ m) ∧
  (⟪a.1 v, v⟫_ℝ + 2 * ⟪a.2 v, h⟫_ℝ ≲ m^2)

/-- Target auxiliary field for the raw stationary construction. -/
def target (b : Modes) (x : X3) : Smear :=
  Real.smoothTransition (5 - 2 * rad x) • generator b x

/-- Raw stationary columns w(b), still to be put in our gauge. We
ask stationarity also after perturbing such a column by a pure gauge
with the indicated bound. (Then a Hilbert argument will find a suitable
perturbation, using the gauge part of `SoundSlice`.) -/
def Columns {m : Hy ℝ} (a a' : Family (Forms m)) (g : Hy (Smearing → FieldPair)) : Prop :=
  ∃ w : Hy (Modes → FieldPair),
    Ev (∀ b, PairTest (exterior m) (w b)) ∧
    Ev (∀ (r : ℝ) b c, w (r • b + c) = r • w b + w c) ∧
    ∀ b : Hy Modes, (‖b‖ ≲ 1) →
      (‖(yCore m).ι (w b)‖ ≲ 1) ∧
      (weight (gauge m (w b) - elliptic m (target b)) ≺ 1) ∧
      ∀ ξ : Hy Smearing, Ev (Test (exterior m) ξ) → (cost m ξ ≲ 1) →
        ∃ η : Hy Smearing, Ev (Test (exterior m) η) ∧
          (‖(hCore m).ι η‖ ≲ 1) ∧
          AtRest a ((yCore m).ι (w b + g ξ)) ((hCore m).ι η) ∧
          AtRest a' ((yCore m).ι (w b + g ξ)) ((hCore m).ι η)

/-- Well-behaved slice, at infinitesimal positive m.
The map g should be the phase part of a pure gauge on exterior tests. -/
structure SoundSlice {m : Hy ℝ} (a a' : Family (Forms m))
    (g : Hy (Smearing → FieldPair)) : Prop where
  norm_a : ‖a‖ ≲ 1
  norm_a' : ‖a'‖ ≲ 1
  symm : Ev (adj a.1 = a.1)
  symm' : Ev (adj a'.1 = a'.1)
  weak (φ ξ : Hy Smearing) :
    Ev (Test (ball m) φ) → Ev (Test (exterior m) ξ) →
    (‖(hCore m).ι φ‖ ≲ 1) → (‖(hCore m).ι ξ‖ ≲ 1) →
    (⟪a.2 ((yCore m).ι (bRaw m φ)), (hCore m).ι ξ⟫_ℝ - lRaw m φ ξ ≺ 1)
  test : Ev (∀ ξ, Test (exterior m) ξ → PairTest (exterior m) (g ξ))
  linear : Ev (∀ (r : ℝ) ξ η, Test (exterior m) ξ → Test (exterior m) η →
    g (r • ξ + η) = r • g ξ + g η)
  strong (ξ : Hy Smearing) :
    Ev (Test (exterior m) ξ) → (cost m ξ ≲ 1) →
    (‖(yCore m).ι (g ξ)‖ ≲ 1) ∧
    (weight (gauge m (g ξ) + elliptic m ξ) ≺ 1)
  fast : Fast a
  columns : Columns a a' g

/-- Time-slice data (all internal). -/
structure Sample where
  m : ℝ
  a : Forms m
  velocity : Forms m
  gaugeMap : Smearing → FieldPair

def Sample.stable (s : Sample) (d K : ℝ) : Prop :=
  Stable d K s.a s.velocity s.gaugeMap

/-- Uniform slab energy, gauge splitting and phase reconstruction. -/
class Seal : Prop where
  uniform (P : Hy (Sample → Prop)) :
    (∀ s : Hy Sample, Ev (P s) →
      Ev (0 < s.m) ∧ (s.m ≺ 1) ∧ SoundSlice s.a s.velocity s.gaugeMap) →
    ∃ d K : ℝ, 0 < d ∧ 0 < K ∧ Ev (∀ s, P s → s.stable d K)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab
