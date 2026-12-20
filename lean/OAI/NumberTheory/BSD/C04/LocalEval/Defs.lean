module

public import OAI.NumberTheory.BSD.C03.LocalStage
import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj Function MeasureTheory

namespace OAI.NumberTheory.BSD.AC.BarePlace

public section

variable {A : AC} [A.Tensor] (v : A.BarePlace)

/-- The basic laws of evaluated weight. Also fix the value on nonlocal
objects by convention, to the ordinary value; no positivity is intended
there. -/
structure BaseLaw (w : A.C.Obj → ℝ) : Prop where
  nonneg {X} (hx : v.IsLocal X) : 0 ≤ w X
  short {X Y Z} (hy : v.IsLocal Y) {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} (h : f.Short g) :
    w X + w Z = w Y
  R (t : ℝ) (B : A.Bundle) : w (v.R t B) = max t 0 * B.rank
  other {X} (hx : ¬ v.IsLocal X) : w X = v.ord.wt X

/-- Tensor law of a state. -/
structure StateLaw (w : A.C.Obj → ℝ) : Prop extends v.BaseLaw w where
  bundle {X} (hx : v.IsLocal X) (B : A.Bundle) :
    w (X ⊗ₒ B.obj) = w X * B.rank

/-- Midpoint law. -/
structure MidLaw (w : A.C.Obj → ℝ) : Prop extends v.StateLaw w where
  midpoint {t : ℝ} (ht : 0 < t)
    {X Y} (hx : v.Killed t X) (hy : v.Killed t Y)
    (B : A.Bundle) (f : v.R t B ⟶ₒ Y) (hf : Surjective f) :
    |t * w (X ⊗ₒ Y) - w X * w Y| ≤
      3 * t * B.rank * (2 * w ((v.red (t/2)).obj X) - w X)

/-- Basic measured-space interface. -/
structure EvalPack where
  E : Type 1
  [top : TopologicalSpace E]
  [compact : CompactSpace E]
  [t2 : T2Space E]
  [ms : MeasurableSpace E]
  [borel : BorelSpace E]
  μ : Measure E
  [prob : IsProbabilityMeasure μ]
  [reg : μ.Regular]
  [pos : μ.IsOpenPosMeasure]
  wt : E → A.C.Obj → ℝ
  base (e) : v.BaseLaw (wt e)
  ext {a b} : (∀ X, v.IsLocal X → wt a X = wt b X) → a = b
  cont (X) : Continuous (fun e => wt e X)
  bary (X) : ∫ e, wt e X ∂μ = v.ord.wt X

namespace EvalPack

attribute [instance] top compact t2 ms borel prob reg pos

structure Special {v : A.BarePlace} (P : v.EvalPack) : Prop where
  spec (d : v.Spec) (e : P.E) (t : ℝ) (B : A.Bundle) (X : B.Cut) :
    P.wt e (d.spec t B X).sub = max t 0 * HeckeWeil.AR.len X

structure Good {v : A.BarePlace} (P : v.EvalPack) : Prop extends P.Special where
  mid (e : P.E) : v.MidLaw (P.wt e)

end EvalPack
end

variable {A : AC} [A.Tensor] (v : A.BarePlace)

private def ordinary : v.EvalPack where
  E := PUnit
  μ := Measure.dirac PUnit.unit
  pos := by
    constructor
    intro U _ h
    have hu : PUnit.unit ∈ U := by obtain ⟨⟨⟩, h⟩ := h; exact h
    simp [hu]
  wt _ := v.ord.wt
  base _ := ⟨v.ord.wt_nonneg, v.ord.wt_short, v.ord_wt_R, fun _ => rfl⟩
  ext _ := Subsingleton.elim ..
  cont _ := continuous_const
  bary X := by simp

private theorem ordinary_special : v.ordinary.Special where
  spec d _ t B X := (Place.ord_len_spec ⟨v, d⟩ t B X)

open Classical in
/-- Choose a good pack if one exists, else the ordinary special fallback. -/
public def evalPack : v.EvalPack :=
  if h : ∃ P : v.EvalPack, P.Good then h.choose else v.ordinary

@[expose] public section

/-- Space of evaluations. -/
@[implicit_reducible] def Eval : Type 1 := v.evalPack.E

instance : TopologicalSpace v.Eval := v.evalPack.top
instance : T2Space v.Eval := v.evalPack.t2
instance : CompactSpace v.Eval := v.evalPack.compact
instance : MeasurableSpace v.Eval := v.evalPack.ms
instance : BorelSpace v.Eval := v.evalPack.borel

def prob : Measure v.Eval := v.evalPack.μ

instance : IsProbabilityMeasure v.prob := v.evalPack.prob
instance : v.prob.Regular := v.evalPack.reg
instance : v.prob.IsOpenPosMeasure := v.evalPack.pos
instance : Nonempty v.Eval := v.prob.nonempty_of_neZero

/-- Good packs exist at monoidal places. -/
class EvalGap : Prop where
  exists_good {A : AC} [A.Tensor] (v : A.BarePlace) [v.IsMonoidal] :
    ∃ P : v.EvalPack, P.Good

theorem evalPack_special : v.evalPack.Special := by
  unfold evalPack
  split
  · rename_i h
    exact h.choose_spec.toSpecial
  · exact v.ordinary_special

theorem evalPack_good [EvalGap] [v.IsMonoidal] : v.evalPack.Good := by
  have h := EvalGap.exists_good v
  rw [evalPack, dite_eq_left h]
  exact h.choose_spec

namespace Eval

variable {v}

/-- Arithmetic API at an evaluation. See `ShaFiniteness.Stage.Slice`. -/
@[implicit_reducible] def slice (e : v.Eval) : Slice A.C :=
  ⟨v.IsLocal, v.evalPack.wt e⟩

theorem slice_ok (e : v.Eval) {X} : e.slice.ok X ↔ v.IsLocal X := Iff.rfl

theorem baseLaw (e : v.Eval) : v.BaseLaw e.slice.wt := v.evalPack.base e

instance (e : v.Eval) : e.slice.Law :=
  v.slice_law _ e.baseLaw.nonneg e.baseLaw.short

theorem midLaw [EvalGap] [v.IsMonoidal] (e : v.Eval) : v.MidLaw e.slice.wt :=
  v.evalPack_good.mid e

@[ext] theorem ext {a b : v.Eval}
    (h : ∀ X, v.IsLocal X → a.slice.wt X = b.slice.wt X) : a = b :=
  v.evalPack.ext h

@[simp] theorem wt_R (e : v.Eval) (t : ℝ) (B : A.Bundle) :
    e.slice.wt (v.R t B) = max t 0 * B.rank :=
  e.baseLaw.R t B

end Eval

/-! ## Continuous lengths and averaging -/

theorem integrable_of_continuous {f : v.Eval → ℝ} (h : Continuous f) :
    Integrable f v.prob :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_wt (X : A.C.Obj) :
    Continuous (fun e : v.Eval => e.slice.wt X) :=
  v.evalPack.cont X

theorem measurable_wt (X : A.C.Obj) :
    Measurable (fun e : v.Eval => e.slice.wt X) :=
  (v.continuous_wt X).measurable

theorem integrable_wt (X : A.C.Obj) :
    Integrable (fun e : v.Eval => e.slice.wt X) v.prob :=
  v.integrable_of_continuous (v.continuous_wt X)

@[simp] theorem integral_wt (X : A.C.Obj) :
    ∫ e : v.Eval, e.slice.wt X ∂v.prob = v.ord.wt X :=
  v.evalPack.bary X

theorem continuous_len {X : A.C.Obj} (U : X.Cut) :
    Continuous (fun e : v.Eval => e.slice.len U) :=
  v.continuous_wt U.sub

theorem measurable_len {X : A.C.Obj} (U : X.Cut) :
    Measurable (fun e : v.Eval => e.slice.len U) :=
  (v.continuous_len U).measurable

theorem integrable_len {X : A.C.Obj} (U : X.Cut) :
    Integrable (fun e : v.Eval => e.slice.len U) v.prob :=
  v.integrable_of_continuous (v.continuous_len U)

@[simp] theorem integral_len {X : A.C.Obj} (U : X.Cut) :
    ∫ e : v.Eval, e.slice.len U ∂v.prob = v.ord.len U :=
  v.integral_wt U.sub

theorem continuous_gap {X : A.C.Obj} (U V : X.Cut) :
    Continuous (fun e : v.Eval => e.slice.gap U V) :=
  (v.continuous_len _).sub (v.continuous_len _)

theorem measurable_gap {X : A.C.Obj} (U V : X.Cut) :
    Measurable (fun e : v.Eval => e.slice.gap U V) :=
  (v.continuous_gap U V).measurable

theorem integrable_gap {X : A.C.Obj} (U V : X.Cut) :
    Integrable (fun e : v.Eval => e.slice.gap U V) v.prob :=
  v.integrable_of_continuous (v.continuous_gap U V)

@[simp] theorem integral_gap {X : A.C.Obj} (U V : X.Cut) :
    ∫ e : v.Eval, e.slice.gap U V ∂v.prob = v.ord.gap U V :=
  by
    simp only [Slice.gap]
    rw [integral_sub (v.integrable_len _) (v.integrable_len _), integral_len, integral_len]

theorem continuous_d1 {X : A.C.Obj} (U V : X.Cut) :
    Continuous (fun e : v.Eval => e.slice.d1 U V) :=
  (v.continuous_gap _ _).add (v.continuous_gap _ _)

theorem measurable_d1 {X : A.C.Obj} (U V : X.Cut) :
    Measurable (fun e : v.Eval => e.slice.d1 U V) :=
  (v.continuous_d1 U V).measurable

theorem integrable_d1 {X : A.C.Obj} (U V : X.Cut) :
    Integrable (fun e : v.Eval => e.slice.d1 U V) v.prob :=
  v.integrable_of_continuous (v.continuous_d1 U V)

@[simp] theorem integral_d1 {X : A.C.Obj} (U V : X.Cut) :
    ∫ e : v.Eval, e.slice.d1 U V ∂v.prob = v.ord.d1 U V :=
  by
    simp only [Slice.d1]
    rw [integral_add (v.integrable_gap _ _) (v.integrable_gap _ _), integral_gap, integral_gap]

end

variable {A' : AC} [A'.Tensor] (w : A'.BarePlace) (F : AddFun A.C A'.C)

/-! ## Functoriality: core data -/

@[expose] public def EvalPull (f : w.Eval → v.Eval) : Prop :=
  ∀ (e : w.Eval) (X), v.IsLocal X → (f e).slice.wt X = e.slice.wt (F.obj X)

open Classical in
/-- The unique pullback compatible with F, if a continuous one exists. -/
public def pullEval : w.Eval → v.Eval :=
  if h : ∃ f, v.EvalPull w F f ∧ Continuous f then h.choose else fun _ => Classical.ofNonempty

public theorem continuous_pullEval : Continuous (v.pullEval w F) := by
  unfold pullEval
  split
  · rename_i h; exact h.choose_spec.2
  · exact continuous_const

public theorem measurable_pullEval : Measurable (v.pullEval w F) :=
  (v.continuous_pullEval w F).measurable

public theorem pullEval_eq {f : w.Eval → v.Eval} (h : v.EvalPull w F f)
    (hc : Continuous f) : v.pullEval w F = f := by
  have h' : ∃ f, v.EvalPull w F f ∧ Continuous f := ⟨f, h, hc⟩
  rw [pullEval, dite_eq_left h']
  exact funext fun e => Eval.ext fun X hx =>
    (h'.choose_spec.1 e X hx).trans (h e X hx).symm

end OAI.NumberTheory.BSD.AC.BarePlace

namespace OAI.NumberTheory.BSD.AC.Place

open HeckeWeil.AR
public section
variable {A : AC} [A.Tensor] (v : A.Place)

/-- Specializations have literal length at every evaluation. -/
@[simp] theorem eval_len_spec (e : v.Eval) (t : ℝ) (B : A.Bundle) (X : B.Cut) :
    e.slice.len (v.spec t B X) = max t 0 * len X :=
  v.evalPack_special.spec v.data e t B X

theorem eval_gap_spec_le (e : v.Eval) (t : ℝ) (B : A.Bundle) (X Y : B.Cut) :
    e.slice.gap (v.spec t B X) (v.spec t B Y) ≤ max t 0 * gap X Y := by
  rw [Slice.gap_eq, eval_len_spec, gap_eq, mul_sub, ← v.eval_len_spec e t B (X ⊓ Y)]
  exact sub_le_sub_left (e.slice.len_mono (v.isLocal_R t B)
    (le_inf (v.spec_mono t B inf_le_left) (v.spec_mono t B inf_le_right))) _

theorem eval_d1_spec_le (e : v.Eval) (t : ℝ) (B : A.Bundle) (X Y : B.Cut) :
    e.slice.d1 (v.spec t B X) (v.spec t B Y) ≤ max t 0 * d1 X Y := by
  rw [d1_eq, mul_add]
  exact add_le_add (v.eval_gap_spec_le ..) (v.eval_gap_spec_le ..)

end
end OAI.NumberTheory.BSD.AC.Place
