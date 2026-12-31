module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Alg

/-!
Exported labels for the Gram experiment.

We keep uncountably many readings, one per first-column integer mark combination,
at each simultaneous first-column probe on the rows. This allows *exact* pullbacks:
pad both probes and marks by zero. We use a subtype of the product space so we need
not re-prove universal properties (e.g. quadraticity) on the pushforward measure.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Var Gram

/-- A knob on a row: phase and amplitude. Sets a first-column probe. -/
structure Knob (M : ModeAlg) where
  phase : unitary M.Mat
  vol : ℝ

variable {M : ModeAlg} {I : Type}

instance : Zero (Knob M) := ⟨⟨1,0⟩⟩
instance : One (Knob M) := ⟨⟨1,1⟩⟩

def Knob.force (k : Knob M) : M.Mat := k.vol • k.phase.val

@[simp] theorem Knob.force_zero : Knob.force (0 : Knob M) = 0 := zero_smul ..

@[simp] theorem Knob.force_one : Knob.force (1 : Knob M) = 1 := one_smul ..

/-- Reading coordinates indexed by probe then mark. -/
abbrev Readings (M : ModeAlg) (I : Type) := (I → Knob M) → (I → ℤ) → ℝ

/-- Ledger records. -/
abbrev Record (Λ I : Type) := (I → Λ) × (I → Triple)

namespace Record

variable {Λ : Type} [Fintype I]

/-- Summed g and T. -/
def g (r : Record Λ I) : Triple := ∑ i, r.2 i
def t (τ : Λ → Triple) (r : Record Λ I) : Triple := ∑ i, τ (r.1 i)

theorem meas_g [MeasurableSpace Λ] : Measurable (g (Λ := Λ) (I := I)) := by
  unfold g
  fun_prop

theorem meas_t [MeasurableSpace Λ] {τ : Λ → Triple} (h : Measurable τ) :
    Measurable (t (I := I) τ) := by unfold t; fun_prop

end Record

variable [Fintype I]

/-- Pointwise reading conditions. -/
structure Readable (f : Readings M I) : Prop where
  quadratic (x) : ∃ Q : QuadraticForm ℝ (I → M.Mat),
    ∀ k, f k x = Q (Knob.force ∘ k)
  model (k) : ∃ H : Matrix I I ℝ,
    H.PosSemidef ∧ H.rank ≤ 4*M.a ∧ ∀ x, f k x = value H x
  vanish (k x) : (∀ i, x i = 0 ∨ (k i).force = 0) → f k x = 0
  turn (k l x) (u : unitary M.Mat) :
    (∀ i, (l i).force = (k i).force * u.val) → f k x = f l x

/-- The Ward label subtype. -/
abbrev Ward (M : ModeAlg) (Λ I : Type) [Fintype I] :=
  Record Λ I × {f : Readings M I // Readable f}

namespace Ward

variable {Λ : Type}

def read (k : I → Knob M) (x : I → ℤ) (w : Ward M Λ I) : ℝ := w.2.val k x

@[fun_prop] theorem meas [MeasurableSpace Λ] (k x) :
    Measurable (read (M := M) (Λ := Λ) (I := I) k x) :=
  (measurable_pi_apply x).comp ((measurable_pi_apply k).comp
    (measurable_subtype_coe.comp measurable_snd))

theorem equiv (w : Ward M Λ I) {k l} (x) (h : ∀ i, (k i).force = (l i).force) :
    w.read k x = w.read l x :=
  w.2.property.turn _ _ _ 1 fun i => by rw [h]; exact (mul_one _).symm

end Ward

open MeasureTheory

/-- The moment requirements under a given measure, record and readings (only
integer sign marks, at unit all-row first-column probe). -/
structure Cash {Λ Ω : Type} [MeasurableSpace Ω]
    (M : ModeAlg) (τ : Λ → Triple) (μ : Measure Ω) (row : Ω → Record Λ I)
    (v : (I → ℤ) → Ω → ℝ) : Prop where
  cal : Calibrated (M.a * Fintype.card I) μ (Record.g ∘ row) (Record.t τ ∘ row)
  signed (x) : (∀ i, x i = 1 ∨ x i = -1) →
    Signed (M.a * Fintype.card I) M.a⁻¹ μ (Record.g ∘ row) (Record.t τ ∘ row) (v x)

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
