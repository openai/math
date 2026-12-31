module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Local evaluations

Definitions for `amb:evaluations`, plus the formal properties of an evaluation.
`v.Eval` is the compact Hausdorff space Ω at a place v; `v.law` is its Radon probability,
of full support. `e.len` is the associated length function given `e : v.Eval`.
These are defined by choosing a space of extreme normalized states decomposing
the ordinary length.

This file is **not** claiming existence of the decomposition. To separate imports
and avoid downstream API dependencies on that hard part, we stage the choice:

1. Basic setup (here), including additivity but not normalization
   (singleton zero evaluation always works thus far).
2. Also attain normalization and barycenter if possible (easy, once we have basic facts
   about ordinary lengths: singleton average evaluation always works).
3. Also attain extremality if possible (hard).

Thus each stage's properties are available with no dependency on proving the next stage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac
open MeasureTheory

variable {R : Arith} (v : Place R)

/-- A compatible length on local objects (zero elsewhere). -/
structure IsPreState (f : R.C → ℝ) : Prop where
  nonneg (X : R.C) : 0 ≤ f X
  off {X : R.C} : ¬ v.IsLocal X → f X = 0
  exact : ∀ ⦃X Y Z⦄ ⦃i : Mor X Y⦄ ⦃p : Mor Y Z⦄, v.IsLocal Y →
    ShortExactA i p → f Y = f X + f Z
  tensor : ∀ (A : R.Bundle) {X}, v.IsLocal X → f (A.obj ⊗ₒ X) = A.rank * f X

/-- A normalized length. -/
structure IsState (f : R.C → ℝ) : Prop extends IsPreState v f where
  window (a b : ℝ) : f (v.window a b) = width a b

def IsExtremeState (f : R.C → ℝ) : Prop :=
  f ∈ Set.extremePoints ℝ {g | v.IsState g}

/-- Candidate evaluation space. -/
structure EvalData where
  Ω : Type
  [top : TopologicalSpace Ω]
  [meas : MeasurableSpace Ω]
  [borel : BorelSpace Ω]
  [t2 : T2Space Ω]
  [compact : CompactSpace Ω]
  [nonempty : Nonempty Ω]
  law : Measure Ω
  [prob : IsProbabilityMeasure law]
  [regular : law.Regular]
  [pos : law.IsOpenPosMeasure]
  len : Ω → R.C → ℝ
  inj : Function.Injective len
  continuous : ∀ X, Continuous fun e => len e X
  preState : ∀ e, v.IsPreState (len e)

namespace EvalData

attribute [instance] top meas borel t2 compact nonempty prob regular pos

variable {v}

structure Represents (D : EvalData v) : Prop where
  state (e) : v.IsState (D.len e)
  integral : ∀ ⦃X⦄, v.IsLocal X → (∫ e, D.len e X ∂D.law) = v.len X

structure Decomposes (D : EvalData v) : Prop extends Represents D where
  extreme (e) : v.IsExtremeState (D.len e)

/-- Singleton space, for the easy stages of the choice. -/
def const {f : R.C → ℝ} (hf : v.IsPreState f) : EvalData v where
  Ω := Unit
  law := Measure.dirac ()
  pos := by
    constructor
    rintro U h ⟨⟨⟩, hu⟩
    simp [hu]
  len _ := f
  inj := fun _ _ _ => Subsingleton.elim _ _
  continuous _ := continuous_const
  preState _ := hf

structure Adequate (D : EvalData v) : Prop where
  represents : (∃ D' : EvalData v, D'.Represents) → D.Represents
  decomposes : (∃ D' : EvalData v, D'.Decomposes) → D.Decomposes

theorem exists_adequate (v : Place R) : ∃ D : EvalData v, D.Adequate := by
  by_cases hd : ∃ D : EvalData v, D.Decomposes
  · obtain ⟨D, h⟩ := hd
    exact ⟨D, fun _ => h.toRepresents, fun _ => h⟩
  by_cases hr : ∃ D : EvalData v, D.Represents
  · obtain ⟨D, h⟩ := hr
    exact ⟨D, fun _ => h, fun h' => (hd h').elim⟩
  have hp : v.IsPreState (fun _ => 0) :=
    ⟨fun _ => le_rfl, fun _ => rfl, by simp, by simp⟩
  exact ⟨const hp, fun h' => (hr h').elim, fun h' => (hd h').elim⟩

end EvalData

def evalData : EvalData v := (EvalData.exists_adequate v).choose

theorem adequate : v.evalData.Adequate := (EvalData.exists_adequate v).choose_spec

/-- Evaluation space at v. -/
def Eval : Type := v.evalData.Ω

instance : TopologicalSpace v.Eval := v.evalData.top
instance : MeasurableSpace v.Eval := v.evalData.meas
instance : BorelSpace v.Eval := v.evalData.borel
instance : T2Space v.Eval := v.evalData.t2
instance : CompactSpace v.Eval := v.evalData.compact
instance : Nonempty v.Eval := v.evalData.nonempty

/-- Law of the evaluations at v. -/
def law : Measure v.Eval := v.evalData.law

instance : IsProbabilityMeasure v.law := v.evalData.prob
instance : v.law.Regular := v.evalData.regular
instance : v.law.IsOpenPosMeasure := v.evalData.pos

namespace Eval

variable {v}

/-- Evaluated length of a local object (zero elsewhere by convention). -/
def len (e : v.Eval) : R.C → ℝ := v.evalData.len e

theorem continuous_len (v : Place R) (X : R.C) : Continuous (fun e : v.Eval => e.len X) :=
  v.evalData.continuous X

variable (e : v.Eval)

theorem isPreState : v.IsPreState e.len := v.evalData.preState _

theorem len_nonneg (X) : 0 ≤ e.len X := e.isPreState.nonneg _

theorem len_off {X} (h : ¬ v.IsLocal X) : e.len X = 0 := e.isPreState.off h

theorem len_exact {X Y Z} {i : Mor X Y} {p : Mor Y Z} (hy : v.IsLocal Y)
    (h : ShortExactA i p) : e.len Y = e.len X + e.len Z :=
  e.isPreState.exact hy h

theorem len_tensor (A : R.Bundle) {X} (hx : v.IsLocal X) :
    e.len (A.obj ⊗ₒ X) = A.rank * e.len X :=
  e.isPreState.tensor A hx

@[ext] theorem ext {e f : v.Eval} (h : ∀ X, v.IsLocal X → e.len X = f.len X) : e = f :=
  v.evalData.inj (show e.len = f.len from funext fun X =>
    by_cases (fun hx => h X hx) (fun hx => (e.len_off hx).trans (f.len_off hx).symm))

end Eval
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
