module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Z
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.UniformMod.Uniform
public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.DegreeOne
public import OAI.NumberTheory.Langlands.FinLaw.EntropyDefs
public import Mathlib.NumberTheory.NumberField.House

/-!
# Arithmetic inputs to `sensors:picard`

Limits are taken as the real coordinate `L` goes to infinity, uniformly in
the compact coordinate. Our samples at length `L` can be used for any
query interval `[b,b+L]`.

Stabilization by large auxiliary letters is needed
to *compare* two samples, but **not** in our cross-separation test
(`Sample.Cross`). We achieve deterministic separation without duplication.

See `System`, `HaveSensorSamples` below.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample

open _root_.NumberField _root_.Filter Topology Sensors

/-- A letter sample `y` with hash into the fixed output group `V`. -/
structure Sample (F : Type) [Field F] [NumberField F] (V : ALab finiteKit) where
  A : Lab finiteKit
  y : A → 𝓞 F
  hash : A → V

variable {F : Type} [Field F] [NumberField F] {V : ALab finiteKit}

abbrev ent {A D : Type} [Finite A] [Nonempty A] (f : A → D) :=
  (FinLaw.unif A).entropy f

namespace Sample

variable (s t : Sample F V)

def unit (u : (𝓞 F)ˣ) : Sample F V := { s with y := fun a => u * s.y a }

def expand (B : Lab finiteKit) (y' : s.A × B → 𝓞 F) : Sample F V where
  A := s.A.prod B
  y := y'
  hash p := s.hash p.1

/-- Witness at w, one digit. -/
def Ready (L : ℝ) (w : FinPlace F) : Prop :=
  L ≤ Real.log w.q ∧ UniformMod s.y w 1

/-- Stabilized matching of samples. Bounds on three discrepancies give
bounds on query distance, output-tag distance and padding-tag distance. -/
def Match (ε : ℝ) : Prop :=
  ∃ (A B : Lab finiteKit) (e : (s.A × A) ≃ (t.A × B)) (i : A ↪ ℤ) (j : B ↪ ℤ),
    ent (fun p => s.y p.1 - t.y (e p).1) ≤ ε ∧
    ent (fun p => s.hash p.1 - t.hash (e p).1) ≤ ε ∧
    ent (fun p => i p.2 - j (e p).2) ≤ ε

/-- Self-subtraction on two copies, fixing the first. -/
def CanSubtract (E : ℝ) : Prop :=
  ∃ e : (s.A × s.A) ≃ (s.A × s.A),
    (∀ p, (e p).1 = p.1) ∧
    ent (fun p => s.y (e p).2 - (s.y p.2 - s.y p.1)) ≤ E ∧
    ent (fun p => s.hash (e p).2 - (s.hash p.2 - s.hash p.1)) ≤ E

/-- Cross-separation test. -/
def Cross (L : ℝ) (w : FinPlace F) : Prop :=
  s.Ready L w ∧ t.Ready L w ∧
  Function.Bijective (fun p : s.A × t.A =>
    ((Ideal.Quotient.mk (w.asIdeal ^ 1) (s.y p.1), Ideal.Quotient.mk (w.asIdeal ^ 1) (t.y p.2)),
      s.hash p.1 - t.hash p.2))

/-- Inputs for one power translation comparison: after adding the low-side
shifts `d`, insert `a` digits exactly (sample with observable y'+d') and
match to the shifted high side. -/
def Power (L : ℝ) (G : Lab finiteKit) (d : G → 𝓞 F) (w : FinPlace F)
    (a : ℕ) (ε : ℝ) : Prop :=
  ∃ (B : Lab finiteKit) (y' : s.A × B → 𝓞 F) (d' : G → 𝓞 F)
      (α : F) (β : B → 𝓞 F) (m : ℕ),
    Nat.card B = w.q ^ a ∧
    (s.expand B y').Match t ε ∧
    w.valuation F α = WithZero.exp (- (a : ℤ)) ∧
    (∀ i g b, ((y' (i,b) + d' g : 𝓞 F) : F) =
      α * ((s.y i + d g : 𝓞 F) : F) + β b) ∧
    L ≤ m * Real.log w.q ∧
    UniformMod (fun p : s.A × G => s.y p.1 + d p.2) w m ∧
    UniformMod (fun p : (s.A × G) × B => y' (p.1.1,p.2) + d' p.1.2) w (m+a)

end Sample

local notation "deg" => Module.finrank ℚ F

/-- Uniformly for large first coordinate. -/
def horizon (F : Type) [Field F] [NumberField F] : Filter (Z F) :=
  comap Prod.fst atTop

/--
Sample family and estimates.

* All entropy bounds in the separation test are ≤ E independently of R.
* Sample heights (normal and shifted) use a possibly R-dependent constant C.
* For every fixed sufficiently high dyadic log-window and fixed powers on
  that window, comparisons to precision ε are available at all sufficiently
  late lengths, using a single low-side shift. In fact our shift can be
  chosen independently of the powers; we don't include that here.
-/
structure System (Good : FinPlace F → Prop) (γ : Additive (PicZero F))
    (E r : ℝ) where
  V : ALab finiteKit
  R : ℝ
  C : ℝ
  k : ℕ
  le_R : r ≤ R
  output : Real.log (Nat.card V) = 2 * R
  C_pos : 0 < C
  k_pos : 0 < k
  S : Z F → Sample F V
  normal : ∀ᶠ z in horizon F,
    Real.log (Nat.card (S z).A) ≤ z.1 + R + 1 ∧
    (∀ i, house ((S z).y i : F) ≤ Real.exp (z.1 / deg + C)) ∧
    ∃ w, Good w ∧ (S z).Ready z.1 w
  near : ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 (0 : Z F),
    ∀ᶠ z in horizon F, ∀ δ ∈ U, ∃ u, ((S z).unit u).Match (S (z+δ)) ε
  separate : ∀ᶠ z in horizon F, ∃ t w,
    Good w ∧ (S z).Cross t z.1 w ∧
    Real.log (Nat.card t.A) ≤ z.1 + R + 1 ∧
    (S z).CanSubtract E ∧ t.CanSubtract E ∧
    (S (z + (0, k • γ))).Match t E
  translate : ∀ᶠ j : ℝ in atTop,
    ∀ (a : FinPlace F → ℕ) (ε : ℝ), 0 < ε → ∀ᶠ z in horizon F,
      ∃ (G : Lab finiteKit) (d : G → 𝓞 F),
        (∀ i g, house (((S z).y i + d g : 𝓞 F) : F) ≤ Real.exp (z.1 / deg + C*j)) ∧
        ∀ w, Good w → Real.log w.q ∈ Set.Icc j (2*j) →
          (S z).Power (S (z + (a w) • Δ w)) z.1 G d w (a w) ε

/-- Arithmetic input. -/
class HaveSensorSamples : Prop where
  obtain_system {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
    (Good : FinPlace F → Prop) (h : ∀ᶠ w in degreeOne F, Good w)
    (γ : Additive (PicZero F)) (hγ : γ ≠ 0) :
    ∃ E : ℝ, 0 < E ∧ ∀ r, Nonempty (System Good γ E r)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample
