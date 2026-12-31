module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX

/-!
# Weighted derivative valuations

We price fields in powers using integer-order
uniform derivative bounds (possibly through boundedly many extra
derivatives for norm conversions; compare Conv.1 and ETests.1).

A `View` holds the common domain of all the tests and their scale
factor, understood up to subpowers — e.g., permitting exponential
growth in time. Domains needn't even respect `Ev` equality of
sequences in general (but of course internal domains do).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- The context in which a field is tested. -/
structure View (K : Scale) (E : Type) where
  /-- Test point belongs to the domain. -/
  has : (ℋ E) → Prop
  /-- Reference size on the **right** of bounds. Used in absolute
  value; if zero, even unit bounds require exact vanishing there. -/
  w : ℋ (E → ℝ)

namespace View

variable {K : Scale} {E : Type}

/-- Internal domain with unit reference size. -/
def of (K : Scale) (s : ℋ (Set E)) : View K E :=
  ⟨fun y => Ev (y ∈ s), fun _ => 1⟩

/-- Unrestricted domain with unit size. -/
def all (K : Scale) (E : Type) : View K E :=
  ⟨fun _ => True, fun _ => 1⟩

variable (d : View K E)

/-- Restrict the domain; keep weight. -/
def restrict (p : (ℋ E) → Prop) : View K E :=
  ⟨fun y => d.has y ∧ p y, d.w⟩

/-- Replace the reference size. -/
def weigh (w : ℋ (E → ℝ)) : View K E :=
  ⟨d.has, w⟩

/-- Forget the weight (reset to 1). -/
def bare : View K E :=
  d.weigh (fun _ => 1)

/-- `d.Sub D`: testing in `D` implies testing in `d`. -/
def Sub (D : View K E) : Prop :=
  ∀ y : ℋ E, d.has y → D.has y ∧ K.g.Dom (D.w y) (d.w y)

variable {F ι : Type}

/-- Growth bound on values, no regularity required. -/
def Bd [Norm F] (b : ℝ) (f : ℋ (E → F)) : Prop :=
  ∀ y : ℋ E, d.has y → K.g.Dom (f y) (d.w y * K.val ^ b)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regular domain and weight for renewal of cap `x`. Each point has an
inward cone of subpower aperture on which the reference size increases
by at most a subpower, through all strictly finer scales. -/
def Reg (x : ℝ) : Prop :=
  ∀ y : ℋ E, d.has y →
  ∃ (v : ℋ E) (δ : ℋ ℝ), K.Bd 0 v ∧ Ev (0 < δ) ∧ K.Lo 0 δ ∧
    ∀ (u : ℋ E), Ev (dist u v ≤ δ) →
    ∀ r : ℝ, max x 0 < r →
    ∀ t : ℋ ℝ, K.Bd (-r) t → Ev (0 ≤ t) →
    d.has (y + t • u) ∧ K.g.Dom (d.w (y + t • u)) (d.w y)

variable [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Growth bound through `n` derivatives, including local `C^n`. -/
def Low (n : ℕ) (b : ℝ) (f : ℋ (E → F)) : Prop :=
  ∀ y : ℋ E, d.has y → K.g.Sym n f y (fun _ => 1) (d.w y * K.val ^ b)

/-- Growth bound through `n` derivatives with loss up to `x` per
additional derivative (if negative use zero). In particular requires
smoothness to every fixed order. -/
def Band (n : ℕ) (x b : ℝ) (f : ℋ (E → F)) : Prop :=
  ∀ m : ℕ, d.Low m (b + ((m - n : ℕ) : ℝ) * max x 0) f

/-- Cap `x`: losses per derivative up to `x` (or zero) over some fixed
growth exponent. -/
def Cap (x : ℝ) (f : ℋ (E → F)) : Prop :=
  ∃ b, d.Band 0 x b f

/-- Zero in powers on this domain: negligible relative to the weights
at all fixed derivative orders. Also used for equivalence by applying to
a difference (even if the summands are not smooth). -/
def Null (f : ℋ (E → F)) : Prop :=
  ∀ n : ℕ, ∀ b : ℝ, d.Low n b f

end View

/-- The causal prefix tested in Part V: before time zero by (at least) a
positive multiple of log K (which may depend on the testing point). -/
def Scale.Past (K : Scale) (t : ℋ ℝ) : Prop :=
  ∃ c : ℝ, c < 0 ∧ Ev (t ≤ c * Real.log K.val)

namespace View

variable {K : Scale} {m : ℕ} (d : View K (X (m + 1)))

/-- Restrict to the macroscopic past. -/
def past : View K (X (m + 1)) :=
  d.restrict (fun x => K.Past (x 0))

/-- Replace reference size by the exponential weight permitting
growth at rate `γ`. -/
def growth (γ : ℋ ℝ) : View K (X (m + 1)) :=
  d.weigh (fun x => Real.exp (γ * x 0))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Periodic in powers.
For exact periodicity use `Ev (Function.Periodic f (X.cons T 0))`. -/
def Repeats (T : ℋ ℝ) (f : ℋ (X (m + 1) → F)) : Prop :=
  ∀ j : ℋ ℤ, d.Null (fun x => f (x + X.cons (j * T) 0) - f x)

end View

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
