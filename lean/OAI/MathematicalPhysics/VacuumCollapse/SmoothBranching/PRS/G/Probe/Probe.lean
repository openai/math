module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-!
# Geometric probe

Open-test version of distinguishing emissions modulo gauge. In the rectangle
induction we can already test a metric and its tangent **inside**
the chamber, without going all the way out to radiation yet.

* `LinProbe`: open obstruction to the tangent being pure gauge
  (with rim condition).
* `API.of_witness`: a criterion using only the test `NoLie` against
  would-be gauge fields with support and decay.

All metrics here are **physical** metric components in outward chamber
coordinates (time `x 0`). No vacuum, gauge, or global hypotheses are needed
in the criterion itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Probe

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise

abbrev Field := V 4 → Mat 4 4

def dom (T : ℝ) : Set (V 4) :=
  {x | x 0 < T ∧ rad (sp x) < 0.121}

def view (u : ℝ) (a : Field) : Field :=
  fun x => Real.exp (-2 * u) • a (x + tx u 0)

/-- Lie derivative. -/
def Lie (g : Field) (Y : V 4 → V 4) : Field :=
  fun x => fderiv ℝ g x (Y x) + ((jacmat Y x)ᵀ * g x + g x * jacmat Y x)

def Fast {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β T : ℝ) (Y : V 4 → E) (k : ℕ) : Prop :=
  ∃ C : ℝ, ∀ x ∈ dom T, ContDiffAt ℝ k Y x ∧ ∀ j ≤ k,
    ‖iteratedFDeriv ℝ j Y x‖ ≤ C * Real.exp (β * x 0)

def NoLie (β : ℝ) (g h : Field) : Prop :=
  ∀ Y, Fast β 0 Y 40 →
    (∀ x ∈ dom 0, 0.12 < rad (sp x) → Y x = 0) →
    ¬ EqOn h (Lie g Y) (dom 0)

/-- Non-gauge witness at an echoing station. -/
def Witness (g h : Field) : Prop :=
  ∃ β p : ℝ,
    Fast (β + 2) 1 h 50 ∧
    (∀ x ∈ dom 1, ContDiffAt ℝ 50 g x ∧ (g x).det ≠ 0) ∧
    0 < p ∧
    (∀ n : ℕ, EqOn (view (-(n : ℝ) * p) g) g (dom 1)) ∧
    NoLie β g h

/-- Pure gauge on a background metric (weak requirements here:
even for singular metrics the Lie derivative makes sense). -/
def PureLie (T : ℝ) (g h : Field) : Prop :=
  (∀ x ∈ dom T, (g x).IsSymm) ∧
  ∃ Y, (∀ x ∈ dom T, ContDiffAt ℝ 2 Y x) ∧
    (∀ x ∈ dom T, 0.12 < rad (sp x) → Y x = 0) ∧
    EqOn h (Lie g Y) (dom T)

def Stable (T : ℝ) (P : Field → Field → Prop) : Prop :=
  ∀ {ι : Type} {l : Filter ι} {a b a' b'}, P a b →
    TendsCOn 3 l a' a (dom T) → TendsCOn 3 l b' b (dom T) →
    ∀ᶠ i in l, P (a' i) (b' i)

/-- Robust incompatibility with being pure gauge. For C³ pairs this
uses only open tests for C³ convergence on compacta. -/
def LinProbe (T : ℝ) (a b : Field) : Prop :=
  ∃ P, Stable T P ∧ P a b ∧ ∀ a' b', P a' b' → ¬ PureLie T a' b'

theorem LinProbe.not_pure {T : ℝ} {a b} (h : LinProbe T a b) : ¬ PureLie T a b := by
  obtain ⟨_, _, h, ns⟩ := h
  exact ns _ _ h

class API : Prop where
  of_witness {g h} : Witness g h → LinProbe 0 g h
  rescale {T g h c} : LinProbe T g h → c ≠ (0 : ℝ) → LinProbe T g (c • h)
  isOpen {ι : Type} {l : Filter ι} {T a b a' b'} : LinProbe T a b →
    TendsCOn 3 l a' a (dom T) → TendsCOn 3 l b' b (dom T) →
    ∀ᶠ i in l, LinProbe T (a' i) (b' i)
  larger {T T' a b} : LinProbe T a b → T ≤ T' → LinProbe T' a b
  congr {T a b c d} : LinProbe T a b →
    EqOn a c (dom T) → EqOn b d (dom T) → LinProbe T c d
  view_iff {T u a b} : LinProbe T (view u a) (view u b) ↔ LinProbe (T + u) a b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Probe
