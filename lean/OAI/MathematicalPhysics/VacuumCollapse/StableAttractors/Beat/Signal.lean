module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Events

/-!
# Cube signals for listening to two-jet interactions

Two probe waves riding on a dark background. The `Signal` says the
finite-difference cube is valid locally, centered at the reference,
and the order-0, single and mixed variations all satisfy polynomial
bounds (strong on the metric g; weak on w and y).

The predicates starting with `Carries` below put the metric variations
under much tighter control: after demodulation we only allow subpower
growth (`Bound` with cap and order zero; in particular spatial derivatives
cost subpower too), or require the variation to be negligible. At the
interaction we also target two leading polarizations (`Hits`). See [V] J2.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak
open ER

/-! ## On neighborhoods of real points -/

/-- Uniform validity in a neighborhood (index-dependent predicate). -/
def Across {E : Type} [TopologicalSpace E] (x : E) (P : ℋ (E → Prop)) : Prop :=
  ∃ D ∈ 𝓝 x, Ev (∀ y ∈ D, P y)

namespace Dark

/-- Agreement with a reference, e.g. after period repetition.
For metrics in our application, agreement is even global. -/
structure Same (u v : Dark) (z : Z) : Prop where
  metric : u.g = v.g
  field : WEq u.w v.w z.1
  transform : WEq u.y v.y z

end Dark

namespace Cube

abbrev center {E : Sort*} (v : Cube E) := v none none

abbrev metric (v : Cube Dark) : Cube TenF :=
  fun i j => (v i j).g

abbrev field (v : Cube Dark) : 𝒲 (Cube TenF) :=
  fun i j => (v i j).w

abbrev transform (v : Cube Dark) : 𝒲 (Cube (Z → ℝ)) :=
  fun i j => (v i j).y

end Cube

/-- The three polynomial bounds we need at an ordinary phase point.
First is an ordinary symbol bound; other two are weak only. -/
structure Moderate (K : Scale) (δ : ℋ ℝ) (v : ℋ (Cube Dark)) (z : Z) : Prop where
  metric : ∀ᶠ U in patches z.1, CubePoly K δ U v.metric
  field : ∀ᶠ U in patches z.1, CubeWPoly K δ U v.field
  transform : ∀ᶠ U in patches z, CubeWPoly K δ U v.transform

/-- Conditions on a cube of dark fields at a phase point. -/
structure Signal (u : Dark) (K : Scale) (δ : ℋ ℝ) (v : ℋ (Cube Dark)) (z : Z) :
    Prop extends Moderate K δ v z where
  same : Across z (fun p => u.Same v.center p)
  readings : Across z (fun p => ∀ i j, (v i j).Reads p)
  vacuum : Across z.1 (fun x => ∀ i j, (v i j).Vac x)

/-- At lobby endpoints (or zero regions). -/
def AllLinear (v : ℋ (Cube Dark)) (z : Z) : Prop :=
  Across z (fun p => ∀ i j, (v i j).Linear p)

/-- A polarization to probe. -/
structure Target where
  /-- Signed multiple of the phase. -/
  wave : ℝ
  amplitude : Ten ℝ

def Target.Valid (t : Target) (g : Ten ℝ) (k : X 4) : Prop :=
  t.wave ≠ 0 ∧ Raw.symC (invTen g) k t.amplitude = 0

/-- Match target amplitude modulo gauge. -/
def Target.Match (t : Target) (k : X 4) (a : Ten ℂ) : Prop :=
  ∃ v : Four ℂ, a = (Complex.ofReal ∘ t.amplitude) + Raw.symMul (Complex.ofReal ∘ k) v

abbrev Tone := X 4 → Ten ℂ

def color (g : Cube TenF) : Cube Tone :=
  fun i j x => Complex.ofReal ∘ g i j x

/-- Complex directions: first probe (`false`), second (`true`). -/
def single (δ : ℝ) (g : Cube TenF) : Bool → Tone
  | false => Cube.left δ (color g)
  | true => Cube.right δ (color g)

def mixed (δ : ℝ) (g : Cube TenF) : Tone :=
  Cube.beat δ (color g)

def mute (k : ℝ) (φ : ScalF) (f : Tone) : Tone :=
  fun x => Complex.exp (-Complex.I * k * φ x) • f x

def Carries (K : Scale) (f : ℋ Tone) (φ : ScalF) (x : X 4) : Prop :=
  ∀ᶠ U in patches x, Bound K U 0 0 (mute K.val φ f)

/-- Demodulated asymptotics locally to order −1/8, with leading
coefficient matching a given polarization at the point. -/
def Hits (K : Scale) (f : ℋ Tone) (t : Target) (φ : ScalF) (x : X 4) : Prop :=
  ∃ a : Tone, t.Match (grad4 φ x) (a x) ∧
    ∀ᶠ U in patches x, COn ⊤ a U ∧ Bound K U 0 (-1/8) (mute K.val (t.wave • φ) f - a)

section
variable (K : Scale) (δ : ℋ ℝ) (g : ℋ (Cube TenF))

/-- On the arc away from the interaction. -/
def Quiet (x : X 4) : Prop :=
  ∀ᶠ U in patches x, (∀ i, Tiny K U (single δ g i)) ∧ Tiny K U (mixed δ g)

variable (φ : Bool → ScalF)

def beatPhase : ScalF := φ false + φ true

/-- On the interaction interval, with phases already scaled. -/
def CarriesPair (x : X 4) : Prop :=
  (∀ i, Carries K (single δ g i) (φ i) x) ∧ Carries K (mixed δ g) (beatPhase φ) x

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
