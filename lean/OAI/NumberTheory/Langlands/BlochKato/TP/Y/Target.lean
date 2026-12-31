module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Display
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pole.Basic
public import OAI.NumberTheory.Langlands.Profile.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Y finite-level interface

Format desired for the single-modulus (before scaling) part of the Y
argument, as input to horizontality. TP Y. Rather than keeping cohomology
at finite modulus, this works entirely with the wires, low-radius
representatives and congruences.

This file is **just definitions**; we aim to meet these requirements in the
TP setup. The statements are intentionally tuned to that use and to what
is needed for the manuscript results, not the most general Y theorems.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad

/-- Uniform constants in the Y independence statement. -/
structure Peaks where
  cost : ℕ
  depth : ℕ → ℝ
  gain : ℕ → ℝ
  cost_pos : 0 < cost
  depth_ge (g : ℕ) : 1 ≤ depth g
  gain_ge (g : ℕ) : 1 ≤ gain g

/-- Uniform parameters. Intended independent of the *whole* finite-level
setup (the actual edge, marker data, groups, modulus, point, etc.). -/
structure Knobs where
  unary : ℕ
  mixed : ℕ → ℕ
  peak : ℕ → Peaks
  unary_pos : 0 < unary
  mixed_pos (n : ℕ) : 0 < mixed n


variable (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Padding twisting parameters used here. -/
abbrev Costs := Cost (Pole K)

/-- Pin unit on a given axis at a rational place. -/
def tack (x : ℕ) (v : Place ℚ) : Costs K :=
  poi x (Pole.pin K (Pin.base v))

/-- Given parameters.

* `V`: markers.
* `E`: entropy point.
* `T`: pulse input space at the reference rectangle.
* `X`: ambient additive space for output pulses.

We do not try to encode compatibility conditions on these parameters: we
give the conclusion in this format so that it is simpler to apply, but it
will be established for specific parameters (the weight, kernels, radius
gauges, etc. supplied by other parts of the construction). -/
structure Board (V : Type) (E : Point) (T X : Type)
    [AddCommGroup X] [Module E.R X] where
  /-- Modulus. -/
  m : ℕ
  /-- Available axes. -/
  uses : ℕ → Prop
  /-- Auxiliary place away from a given place. -/
  aux : Place ℚ → Place ℚ
  /-- Heights of markers. -/
  wt : V → ℝ
  /-- Mixed height against a time-group element. -/
  pair : V → V → TimeGroup K → ℝ
  /-- Seam usable at a given threshold width. -/
  fair : Profile K → ℝ → Prop
  /-- Pin slot at depth on x covered by a pin slot at depth on y. -/
  cover : Profile K → Place ℚ → ℝ → ℝ → Prop
  /-- Rectangle. -/
  W : Costs K → Submodule E.R X
  /-- Vanishing kernel (seam on x,y). -/
  ker : Profile K → ℕ → ℕ → Costs K → Submodule E.R X
  /-- Input radius bound. -/
  small : ℝ → T → Prop
  /-- Output radius bound. -/
  low : Costs K → ℝ → X → Prop

variable {K} {V : Type} [AddCommGroup V] [Module ℚ V] {E : Point} {T X : Type}
  [AddCommGroup T] [Module E.R T] [AddCommGroup X] [Module E.R X]
  (s : Board K V E T X)

namespace Board

/-- Twist of a critical-width rectangle at the given slot depth. -/
def crit (x : ℕ) (v : Place ℚ) (h : ℝ) : Costs K :=
  (h - 1) • tack K x (s.aux v)

/-- Z-maps: response defects indexed by axis, marker, amplitude, place,
and depth. -/
abbrev Moves (_s : Board K V E T X) :=
  ℕ → V → ℕ → Place ℚ → ℝ → (T →ₗ[E.R] X)

/-- Charge scale (unnormalized). -/
def price : ℝ := 1 + Real.log s.m


/-- Basic unary laws. -/
structure Plays (c : ℕ) (Z : s.Moves) : Prop where
  mem {x} (hx : s.uses x) {p} (hp : s.wt p = 1) {a} (ha : 0 < a) (v)
    {h} (hh : 1 ≤ h) (t) :
    Z x p a v h t ∈ s.W (s.crit x v h)
  compat {x} (hx : s.uses x) {p} (hp : s.wt p = 1) {a} (ha : 0 < a) (v)
    {h h'} (hh : 1 ≤ h) (ge : h ≤ h') (t) :
    Z x p a v h' t - Z x p a v h t ∈ s.W (s.crit x v h' - h • tack K x v)
  radius {x} (hx : s.uses x) {p} (hp : s.wt p = 1) {a : ℕ} (ha : 0 < a) (v)
    {h} (hh : 1 ≤ h) {R} (hR : 1 ≤ R) {t} (ht : s.small R t) {H : ℝ} (hH : 2 ≤ H) :
    E.Force (c * h * s.price / H) fun m =>
      s.low (s.crit x v h) (R * a * H ^ c) (m • Z x p a v h t)

/-- A list is orthonormal for height. -/
def Ortho {ι : Type} [Fintype ι] (p : ι → V) : Prop :=
  ∀ r : ι → ℚ, s.wt (∑ i, r i • p i) = ∑ i, (r i : ℝ) ^ 2

/-- Charged independence. -/
def Independent (ι : Type) [Fintype ι] (pk : Peaks) (Z : s.Moves) : Prop :=
  ∀ {p : ι → V}, s.Ortho p →
  ∀ {x}, s.uses x → ∀ v {g : ℕ}, 2 ≤ g →
    let h := pk.depth g
    let c := pk.gain g
    ∀ {a : ℕ}, 0 < a → c * s.price ^ pk.cost ≤ a →
    ∀ {B A : ℝ}, 1 ≤ B → B ≤ A → a * A ≤ s.m →
    ∀ {t : ι → T}, (∀ i, s.small A (t i)) →
    ∀ {w : X}, w ∈ s.W 0 →
      s.low (s.crit x v h) (a * B / c) ((∑ i, Z x (p i) a v h (t i)) - w) →
    E.Force (pk.cost * (1 + Real.log (A / B) / Real.log g))
      (fun m => ∀ i, s.small B (m • t i))

/-- Auxiliary widening in the output of horizontal interpolation. -/
def checkAt (D : Costs K) (e : Profile K) (x y : ℕ) (v : Place ℚ) (h k : ℝ) : Costs K :=
  D + (4 * h) • tack K x (s.aux v) + (k + 4 * e.moment) • tack K y (s.aux v)

/-- Charged horizontal interpolation. -/
def Bridges (ι : Type) [Fintype ι] (C : ℕ) (Z : s.Moves) : Prop :=
  ∀ {x y}, s.uses x → s.uses y → x ≠ y →
  ∀ {e τ}, s.fair e τ →
  ∀ {p}, s.wt p = 1 →
  ∀ {q : ι → V}, (∀ i, s.wt (q i) = 1) →
  ∀ (b : ℤ) (c : ι → ℤ) (f : ℤ) {r : ℝ}, 1 ≤ r →
    |((f * b : ℤ) : ℝ)| ≤ r → (∀ i, |((f * c i : ℤ) : ℝ)| ≤ r) → |(f : ℝ)| ≤ r →
  ∀ {a : ℕ}, 0 < a →
  ∀ {u : ℝ}, 0 ≤ u →
    (∀ z, 0 < e z →
      s.pair (a • b • p) (-(a • ∑ i, c i • q i)) z ≤ u) →
  ∀ {P Q : Pole K}, 0 ≤ P → 0 ≤ Q →
    τ < 1 + Pole.width P → τ < 1 + Pole.width Q →
  ∀ (S : Finset (Place ℚ)) (h k : Place ℚ → ℝ),
    (∀ v ∈ S, 1 ≤ h v ∧ 1 ≤ k v ∧ s.cover e v (h v) (k v)) →
  ∀ {R}, 1 ≤ R → ∀ {t}, s.small R t → ∀ {H : ℝ}, 2 ≤ H →
    let D := poi x P + poi y Q
    E.Force (C * s.price * (e.mass + e.moment) * (u + (∑ v ∈ S, h v) / H))
      (fun m => ∃ g ∈ s.W D, ∀ v ∈ S,
        let d := s.checkAt D e x y v (h v) (k v)
        ∃ z ∈ s.W d, s.low d (R * r * H ^ C) z ∧
          (f * b) • Z x p a v (h v) (m • t) -
            (∑ i, (f * c i) • Z y (q i) a v (k v) (m • t)) - g - z ∈
            (s.ker e x y d ⊔ s.W (d - h v • tack K x v) : Submodule E.R X))

/-- Combined Y conclusions (fixed modulus). -/
structure Laws (k : Knobs) (Z : s.Moves) : Prop where
  plays : s.Plays k.unary Z
  independent (ι : Type) [Fintype ι] :
    s.Independent ι (k.peak (Fintype.card ι)) Z
  bridges (ι : Type) [Fintype ι] :
    s.Bridges ι (k.mixed (Fintype.card ι)) Z

end Board
end OAI.NumberTheory.Langlands.BlochKato.TP.Y
