module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open MeasureTheory Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Coh.Place

/-- The two cross inequalities. -/
def Crosses {W : Coh} (v : W.Place) (L : W.C.Ob → ℝ) : Prop :=
  ∀ ⦃s X Y⦄, 0 < s → v.Killed s X → v.Local Y →
    let Y' := Y.sub (v.power s Y)
    s * L (X * Y') ≤ L X * L (v.red s Y) ∧
    L X * L (v.red s Y') ≤ s * L (X * Y)

/-- Package of evaluations for one place. -/
structure EvalPack {W : Coh} (v : W.Place) where
  Ω : Type 1
  [top : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  [haus : T2Space Ω]
  [meas : MeasurableSpace Ω]
  [borel : BorelSpace Ω]
  law : Measure Ω
  [prob : IsProbabilityMeasure law]
  [regular : law.Regular]
  [pos : law.IsOpenPosMeasure]
  L : Ω → W.C.LocLen
  local_full (ω) (X : W.C.Ob) : (L ω).Local X.full ↔ v.Local X
  cont (U) : Continuous fun ω => L ω U
  sep {ω₁ ω₂} :
    (∀ X, v.Local X → (L ω₁).obj X = (L ω₂).obj X) → ω₁ = ω₂
  average {X : W.C.Ob} {U} :
    v.Local X → U ≤ X.full → (∫ ω, L ω U ∂law) = W.charge U / v.weight
  tape (ω) {h} : 0 ≤ h → (L ω).obj (v.tape h) = h
  bundle_mul (ω) {A X} :
    W.Bundle A → v.Local X → (L ω).obj (A * X) = W.r A * (L ω).obj X
  mul_pos (ω) {X Y} :
    v.Local X → v.Local Y →
    0 < (L ω).obj X → 0 < (L ω).obj Y → 0 < (L ω).obj (X * Y)
  crosses (ω) : v.Crosses (L ω).obj
  spec (ω) {h A X} :
    0 ≤ h → v.Dom A X → L ω (v.spec h A X) = h * len X
  spec_mul (ω) {h A X B U} :
    0 ≤ h → v.Dom A X → W.Bundle B → U ≤ (v.red h B).full →
    L ω (v.spec h A X * U) = len X * L ω U

namespace EvalPack
attribute [instance] top compact haus meas borel prob regular pos

/-- Compatibility along a place-preserving map. -/
def Match {W V : Coh} [W.Strict] [V.Strict] {v : W.Place} {w : V.Place}
    (p : EvalPack v) (q : EvalPack w) (F : W.Map V) : Prop :=
  ∃ f : q.Ω → p.Ω, Continuous f ∧ q.law.map f = p.law ∧ Function.Surjective f ∧
    ∀ (ω : q.Ω) ⦃X U⦄, v.Local X → U ≤ X.full → p.L (f ω) U = q.L ω (F.c.cut U)

end EvalPack
end Coh.Place

class EvalTheory : Prop where
  exists_pack : ∃ p : ∀ {W : Coh} [W.Strict] (v : W.Place), v.EvalPack,
    ∀ {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V) (v : W.Place) (w : V.Place),
      F.Places v w → (p v).Match (p w) F

namespace Coh.Place

variable [EvalTheory] {W : Coh} [W.Strict] (v : W.Place)

def evalPack : EvalPack v := EvalTheory.exists_pack.choose v

/-- The compact space of evaluations. -/
def Ev : Type 1 := v.evalPack.Ω

instance : TopologicalSpace v.Ev := v.evalPack.top
instance : CompactSpace v.Ev := v.evalPack.compact
instance : T2Space v.Ev := v.evalPack.haus
instance : MeasurableSpace v.Ev := v.evalPack.meas
instance : BorelSpace v.Ev := v.evalPack.borel

/-- The law on evaluations. -/
def law : Measure v.Ev := v.evalPack.law

instance : IsProbabilityMeasure v.law := v.evalPack.prob
instance : v.law.Regular := v.evalPack.regular
instance : v.law.IsOpenPosMeasure := v.evalPack.pos
instance : Nonempty v.Ev := nonempty_of_isProbabilityMeasure v.law

/-- Evaluated length of local cuts and objects. -/
def Ev.len {v : W.Place} (ω : v.Ev) : W.C.LocLen := v.evalPack.L ω

theorem continuous_len (U) : Continuous fun ω : v.Ev => ω.len U :=
  v.evalPack.cont U

theorem continuous_len_obj (X : W.C.Ob) : Continuous fun ω : v.Ev => ω.len.obj X :=
  v.continuous_len _

theorem integral_len {X U} (hx : v.Local X) (hu : U ≤ X.full) :
    (∫ ω, ω.len U ∂v.law) = W.charge U / v.weight :=
  v.evalPack.average hx hu

theorem integral_len_obj {X} (hx : v.Local X) :
    (∫ ω, ω.len.obj X ∂v.law) = W.d X / v.weight :=
  v.integral_len hx le_rfl

namespace Ev
variable {v} (ω : v.Ev)

theorem ext_obj {ω₁ ω₂ : v.Ev}
    (h : ∀ X, v.Local X → ω₁.len.obj X = ω₂.len.obj X) : ω₁ = ω₂ :=
  v.evalPack.sep h

@[simp] theorem local_full_iff {X : W.C.Ob} : ω.len.Local X.full ↔ v.Local X :=
  v.evalPack.local_full ω X

theorem local_full {X} (h : v.Local X) : ω.len.Local X.full :=
  ω.local_full_iff.mpr h

theorem len_tape {h} (hh : 0 ≤ h) : ω.len.obj (v.tape h) = h :=
  v.evalPack.tape ω hh

theorem len_bundle_mul {A X} (ha : W.Bundle A) (hx : v.Local X) :
    ω.len.obj (A * X) = W.r A * ω.len.obj X :=
  v.evalPack.bundle_mul ω ha hx

theorem len_mul_pos {X Y} (hx : v.Local X) (hy : v.Local Y)
    (px : 0 < ω.len.obj X) (py : 0 < ω.len.obj Y) : 0 < ω.len.obj (X * Y) :=
  v.evalPack.mul_pos ω hx hy px py

theorem crosses : v.Crosses ω.len.obj := v.evalPack.crosses ω

theorem len_spec {h A X} (hh : 0 ≤ h) (hx : v.Dom A X) :
    ω.len (v.spec h A X) = h * OAI.NumberTheory.HeckeWeil.AR.len X :=
  v.evalPack.spec ω hh hx

theorem len_spec_mul {h A X B U} (hh : 0 ≤ h) (hx : v.Dom A X)
    (hb : W.Bundle B) (hu : U ≤ (v.red h B).full) :
    ω.len (v.spec h A X * U) = OAI.NumberTheory.HeckeWeil.AR.len X * ω.len U :=
  v.evalPack.spec_mul ω hh hx hb hu

end Ev
end Coh.Place

namespace Coh.Map.Places

variable [EvalTheory] {W V : Coh} [W.Strict] [V.Strict]
    {F : W.Map V} {v : W.Place} {w : V.Place} (h : F.Places v w)
include h

theorem exists_eval : ∃ f : w.Ev → v.Ev, Continuous f ∧ w.law.map f = v.law ∧
    Function.Surjective f ∧ ∀ ω ⦃X U⦄,
      v.Local X → U ≤ X.full → (f ω).len U = ω.len (F.c.cut U) :=
  EvalTheory.exists_pack.choose_spec F v w h

/-- Restriction of evaluations. -/
def eval : w.Ev → v.Ev := h.exists_eval.choose

theorem continuous_eval : Continuous h.eval := h.exists_eval.choose_spec.1
theorem measurable_eval : Measurable h.eval := h.continuous_eval.measurable
theorem map_eval : w.law.map h.eval = v.law := h.exists_eval.choose_spec.2.1
theorem eval_surjective : Function.Surjective h.eval := h.exists_eval.choose_spec.2.2.1

theorem len_eval (ω : w.Ev) {X U} (hx : v.Local X) (hu : U ≤ X.full) :
    (h.eval ω).len U = ω.len (F.c.cut U) :=
  h.exists_eval.choose_spec.2.2.2 ω hx hu

theorem len_eval_obj (ω : w.Ev) {X} (hx : v.Local X) :
    (h.eval ω).len.obj X = ω.len.obj (F.c.ob X) := by
  have hf : F.c.cut X.full = (F.c.ob X).full := Sheet.Map.PP.full X (Sheet.Map.Total.all X)
  rw [LocLen.obj, h.len_eval ω hx le_rfl, hf, LocLen.obj]

end Coh.Map.Places
end OAI.NumberTheory.BSD.RADCOM
