module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

open Filter Set Metric
open scoped Topology
open OAI.MathematicalPhysics.NewtonianGravity.NC

/-! ## Clock coordinates -/

def denom (v e : ℝ) : ℝ := v ^ 2 / 2 - e

/-- Radial clock domain: outgoing or negative-energy,
at positive radius (assuming positive attraction). -/
def Forward (v e : ℝ) : Prop := 0 < denom v e ∧ (e < 0 ∨ 0 < v)

/-- With `Forward v e`, clock coefficient c (κ/T in the application), the
integral `c × ∫_{v}^{∞} denom(w,e)^{-2} dw`, writing w = v + 1/u - 1. -/
def clock (c v e : ℝ) : ℝ :=
  c * ∫ u : ℝ in 0..1,
    u ^ 2 / (((v - 1) * u + 1) ^ 2 / 2 - e * u ^ 2) ^ 2

/-- Clock-coordinate chart domain. -/
def Regular (c t e : ℝ) : Prop :=
  0 < c ∧ ∃ v, Forward v e ∧ clock c v e = t

open Classical in
def velocity (c t e : ℝ) : ℝ :=
  if h : Regular c t e then h.2.choose else 0

def radius (κ c t e : ℝ) : ℝ := κ / denom (velocity c t e) e

/-- For c > 0, the negative energy giving turnaround at clock 1. -/
def critical (c : ℝ) : ℝ := -(clock c 0 (-1) ^ (2 / 3 : ℝ))

/-- (Clock, angular record, radial energy). -/
abbrev Knot (Z : Type) := ℝ × Z × ℝ

/-- (Angular record, radius, velocity). Physical orientation, no dyadic scaling. -/
abbrev Reduced (Z : Type) := Z × ℝ × ℝ

variable {Z : Type}

def orient (b : Bool) (x : ℝ) : ℝ := if b then x else -x

def toReduced (κ c : ℝ) (b : Bool) (ε : ℝ) (y : Knot Z) : Reduced Z :=
  (y.2.1, radius κ c y.1 y.2.2 / ε ^ 2, orient b (velocity c y.1 y.2.2 * ε))

def toKnot (κ c : ℝ) (b : Bool) (ε : ℝ) (x : Reduced Z) : Knot Z :=
  let v := orient b x.2.2 / ε
  let e := v ^ 2 / 2 - κ / (ε ^ 2 * x.2.1)
  (clock c v e, x.1, e)

/-! ## Profile -/

/-- The compact model band within a block (clock advanced by up to 7).
For c₀ > 0, at the lowest energy in the band the turn clock is 8. -/
def profile (c₀ : ℝ) (z₀ : Z) : Set (Knot Z) :=
  Icc (1 / 8) 8 ×ˢ ({z₀} ×ˢ Icc (critical c₀ / 4) 0)

/-- Knot in a δ-buffer of the band at c₀, and regular for c. -/
def Good [NormedAddCommGroup Z] (c₀ : ℝ) (z₀ : Z) (δ c : ℝ) (y : Knot Z) : Prop :=
  (∃ x ∈ profile c₀ z₀, dist y x < δ) ∧ Regular c y.1 y.2.2

/-! ## Dyadic layout -/

/-- Inverse square-root radius scale. -/
def dy (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

structure Layout where
  J : Bool → ℕ
  K : ℕ

namespace Layout

variable (l : Layout)

def span (b : Bool) : ℕ := 8 ^ l.K - 8 ^ (l.J b)

def total : ℕ := l.span true + l.span false

/-- Side of step i in chronological order on the whole excursion. -/
def side (i : ℕ) : Bool := decide (i < l.span true)

/-- Its local index, counting in positive leg direction. -/
def offset (i : ℕ) : ℕ := if l.side i then i else l.total - 1 - i

def level (i : ℕ) : ℕ :=
  Nat.log 8 (8 ^ (l.J (l.side i)) + l.offset i)

end Layout

/-! ## Steps -/

/-- Step data, for instance between successive binary apocenters. -/
structure Step (P Z : Type) where
  next : P → ℝ → Knot Z → Knot Z
  yaw : P → ℝ → Knot Z → ℝ
  time : P → ℝ → Knot Z → ℝ

variable {P : Type}

/-- Marked point with additional yaw and time. -/
abbrev Mark (Z : Type) := Reduced Z × ℝ × ℝ

/-- From mark to mark in positive leg direction. -/
def Step.Follows (S : Step P Z) (p : P) (κ c : ℝ) (b : Bool) (ε : ℝ)
    (y : Knot Z) (u v : Mark Z) : Prop :=
  u.1 = toReduced κ c b ε y ∧
  v.1 = toReduced κ c b ε (S.next p ε y) ∧
  v.2 = u.2 + (S.yaw p ε y, S.time p ε y)

/-- Pair of steps with common radial parameters. -/
structure Engine (P Z : Type) where
  κ : P → ℝ
  c : P → ℝ
  step : Bool → Step P Z

/-! ## Excursions -/

/-- (Pair of clocks at respective first boundaries, common terminal angular record). -/
abbrev Ports (Z : Type) := (ℝ × ℝ) × Z

def Ports.t (s : Ports Z) (b : Bool) : ℝ := if b then s.1.1 else s.1.2

def Ports.IsCenter (s : Ports Z) : Prop :=
  ∀ b, s.t b ∈ Icc (1 / 8) 1

/-- Family of excursions, one for each parameter and ports.

`endpt` reads out either endpoint knot. `mark i` is the marked point at index i,
in chronological order (at the juncture between steps i-1 and i for interior i).
`knot i` is the oriented input for step i: i.e. the knot at mark i in the outbound
leg, at mark i+1 in the inbound leg. -/
structure Tour (P Z : Type) where
  endpt : Bool → P × Ports Z → Knot Z
  mark : ℕ → P × Ports Z → Mark Z
  knot : ℕ → P × Ports Z → Knot Z
  back : Bool → P × Knot Z → Ports Z

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]

/-! ### Step hypotheses -/

structure Step.Ready (S : Step P Z) (p₀ : P) (c₀ : ℝ) (z₀ : Z) : Prop where
  nc : ∀ y₀ ∈ profile c₀ z₀,
    NCAt (fun (p, ε, y) => (S.next p ε y, S.yaw p ε y, S.time p ε y)) (p₀, 0, y₀)
  model : ∀ y₀ ∈ profile c₀ z₀,
    ∃ f : P × ℝ × Knot Z → Knot Z × ℝ,
      AnalyticAt ℝ f (p₀, 0, y₀) ∧
      ∀ᶠ x in 𝓝 (p₀, 0, y₀),
        let (p, ε, y) := x
        (S.next p ε y, S.yaw p ε y) =
          (y + (ε ^ 3, 0, 0), 0) + ε ^ 4 • f x

structure Engine.Ready (e : Engine P Z) (p₀ : P) (z₀ : Z) : Prop where
  k_pos : 0 < e.κ p₀
  c_pos : 0 < e.c p₀
  k_nc : NCAt e.κ p₀
  c_nc : NCAt e.c p₀
  step : ∀ b, (e.step b).Ready p₀ (e.c p₀) z₀

/-! ### Parabolic seam -/

/-- Seam condition on one leg, given its starting knot and a limiting angular record.
`I n` can for example assert that a state is visited during a sufficiently late part
of a parabolic trajectory, with n a cycle count. -/
structure Seam
    (e : Engine P Z) (p₀ : P) (z₀ : Z) (δ tol : ℝ)
    (b : Bool) (J : ℕ) (a : Knot Z) (z : Z)
    (I : ℕ → Reduced Z → Prop) : Prop where
  start : I 0 (toReduced (e.κ p₀) (e.c p₀) b (dy J) a)
  step : ∀ j ≥ J, ∀ y : Knot Z,
    Good (e.c p₀) z₀ δ (e.c p₀) y →
    Good (e.c p₀) z₀ δ (e.c p₀) ((e.step b).next p₀ (dy j) y) →
    ∀ n, I n (toReduced (e.κ p₀) (e.c p₀) b (dy j) y) →
      I (n + 1) (toReduced (e.κ p₀) (e.c p₀) b (dy j)
        ((e.step b).next p₀ (dy j) y))
  energy : ∀ n x, I n x → |x.2.1 * x.2.2 ^ 2 / 2 - e.κ p₀| ≤ tol
  lim : ∀ η > 0, ∀ᶠ n in atTop, ∀ x, I n x → dist x.1 z < η

/-! ### Conclusions -/

namespace Tour

variable (t : Tour P Z)

/-- Following actual steps within the given buffers, in both legs. -/
structure Valid
    (e : Engine P Z) (p₀ : P) (z₀ : Z) (δ : ℝ)
    (l : Layout) (x : P × Ports Z) : Prop where
  clock : ∀ b, (t.endpt b x).1 = x.2.t b
  start : t.mark 0 x =
    (toReduced (e.κ x.1) (e.c x.1) true (dy (l.J true)) (t.endpt true x), 0, 0)
  finish : (t.mark l.total x).1 =
    toReduced (e.κ x.1) (e.c x.1) false (dy (l.J false)) (t.endpt false x)
  terminal : (t.mark (l.span true) x).1.1 = x.2.2
  endpt_good : ∀ b, Good (e.c p₀) z₀ δ (e.c x.1) (t.endpt b x)
  step : ∀ i, i < l.total →
    let b := l.side i
    let ε := dy (l.level i)
    let y := t.knot i x
    let u := t.mark i x
    let v := t.mark (i + 1) x
    Good (e.c p₀) z₀ δ (e.c x.1) y ∧
    Good (e.c p₀) z₀ δ (e.c x.1) ((e.step b).next x.1 ε y) ∧
    (e.step b).Follows x.1 (e.κ x.1) (e.c x.1) b ε y
      (if b then u else v) (if b then v else u)
  yaw : ∀ i ≤ l.total, |(t.mark i x).2.1| < δ

/-- Radius for endpoint inversion.
A negative power of the turnaround scale 4^K. -/
def radius (K : ℕ) : ℝ := dy K ^ 12

/-- Uniform analytic estimates; true on the full mixed-input ball. Inversion at
either endpoint, with backtracking estimates about the half-size ball. -/
structure Bounds (x₀ : P × Ports Z) (ρ M : ℝ) (l : Layout) : Prop where
  endpt : ∀ b, ABound ρ (t.endpt b) x₀ M
  mark : ∀ i ≤ l.total, ABound ρ (t.mark i) x₀ (radius l.K)⁻¹
  knot : ∀ i, i < l.total → ABound ρ (t.knot i) x₀ M
  left_inv : ∀ x ∈ ball x₀ ρ, ∀ b, t.back b (x.1, t.endpt b x) = x.2
  right_inv : ∀ x ∈ ball x₀ (ρ / 2), ∀ b,
    ABound (radius l.K) (t.back b) (x.1, t.endpt b x) M ∧
    ∀ y ∈ ball (x.1, t.endpt b x) (radius l.K),
      (y.1, t.back b y) ∈ ball x₀ ρ ∧ t.endpt b (y.1, t.back b y) = y.2

/-- Parallel predictions instance, including endpoint inversion. -/
structure RunsAt {α : Type} (C : Ctx α) (l : α → Layout)
    (tours : α → Tour P Z) (x : α → P × Ports Z) : Prop where
  endpt : ∀ b, RunsR .nc C x ↔
    RunsR .nc C (fun a => ((x a).1, (tours a).endpt b (x a)))
  mark : RunsR .nc C x → ∀ i, Runs .nc C i → (∀ᶠ a in C.l, i a ≤ (l a).total) →
    RunsR .nc C (fun a => (tours a).mark (i a) (x a))
  knot : RunsR .nc C x → ∀ i, Runs .nc C i → (∀ᶠ a in C.l, i a < (l a).total) →
    RunsR .nc C (fun a => (tours a).knot (i a) (x a))

end Tour

/-- Family as the large scale varies. -/
structure Excursions
    (e : Engine P Z) (p₀ : P) (s₀ : Ports Z)
    (δ ρ tol : ℝ) (J : Bool → ℕ) (tours : ℕ → Tour P Z) : Prop where
  valid : ∀ᶠ K in atTop, ∀ x ∈ ball (p₀, s₀) ρ,
    (tours K).Valid e p₀ s₀.2 δ ⟨J, K⟩ x
  bounds : ∃ M > 0, ∀ᶠ K in atTop, (tours K).Bounds (p₀, s₀) ρ M ⟨J, K⟩
  runs : ∀ {α : Type} (C : Ctx α) (K : α → ℕ) (x : α → P × Ports Z),
    Runs .nc C K → C.Poly K → Tendsto K C.l atTop →
    (∀ᶠ a in C.l, x a ∈ ball (p₀, s₀) ρ) →
      Tour.RunsAt C (fun a => ⟨J, K a⟩) (fun a => tours (K a)) x
  converges : ∀ s ∈ ball s₀ ρ, ∀ b a I,
    Seam e p₀ s₀.2 δ tol b (J b) a s.2 I →
    a.1 = s.t b → a ∈ ball (s₀.t b, s₀.2, 0) ρ →
    Tendsto (fun K => (tours K).endpt b (p₀, s)) atTop (𝓝 a)

/-- Main legs lemma, in proposition form to separate the implementation from
its use in the parabolic call. -/
def ExcursionPrinciple : Prop :=
  ∀ {P Z : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]
    (e : Engine P Z) (p₀ : P) (z₀ : Z),
  e.Ready p₀ z₀ → ∀ δ > 0,
  ∃ ρ > 0, ∃ tol > 0, ∃ Jmin,
  ∀ J : Bool → ℕ, (∀ b, Jmin ≤ J b) →
  ∀ s₀ : Ports Z, s₀.IsCenter → s₀.2 = z₀ →
    ∃ tours, Excursions e p₀ s₀ δ ρ tol J tours

end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic
