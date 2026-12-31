module

public import OAI.NumberTheory.Langlands.EN.Em.EmitterBasic
public import OAI.NumberTheory.Langlands.GradeDefs

/-!
# Emitter grades

Paper 7, wave-entropy, EN2.

For additive labels, the states obtained by grading the state of an
emitter along a flag are themselves emitters. Here we collect the basic
consequences of the EN1 grading theorem and displacement theory which
will feed the lattice construction. These are the `EmCore` facts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open ALab Lab

variable {K : LabelKit}

/-- Basic grading and ordering facts. -/
class EmCore (G : Geo K) : Prop where
  cap {A L Q} (f : Flag A L Q) (x : Em G L) :
    Capped Q (f.quot x.state) ∧ Capped A (f.ker x.state)
  quot_arrow {A L Q} (f : Flag A L Q) (x : Em G L) :
    Emit Q f.p.toMap x.state (f.quot x.state)
  ker_arrow {A L Q} (f : Flag A L Q) (x : Em G L) :
    Emit L f.i.toMap (f.ker x.state) x.state
  quot_test {A L Q} (f : Flag A L Q) (x : Em G L)
    {B : ALab K} {g : Map Q.lab B.lab} {y : State G B.lab} :
    Emit B (g.comp f.p.toMap) x.state y → Emit B g (f.quot x.state) y
  ker_test {A L Q} (f : Flag A L Q) (x : Em G L)
    {B : Lab K} {g : Map B A.lab} {y : State G B} :
    Emit L (f.i.toMap.comp g) y x.state → Emit A g y (f.ker x.state)
  grade_tens {A B : Lab K} (x : State G A) (y : State G B) :
    grade (x ⊗ₑ y) = (x, y)
  lon_grade {A L Q} (f : Flag A L Q) (x : Em G L) :
    lon (f.quot x.state) + lon (f.ker x.state) = lon x.state
  dist_grade {A L Q} (f : Flag A L Q) (x y : Em G L) :
    dist (f.quot x.state) (f.quot y.state)^2 +
    dist (f.ker x.state) (f.ker y.state)^2 ≤ dist x y ^ 2
  ordered_sq {A} {x y : Em G A} {s : ℝ} (hs : 0 ≤ s) (h : x ≤ y)
    (k : y ≤ x.translate s) :
    dist x y ^ 2 ≤ s * (lon y.state - lon x.state)
  translate_le {A} (x : Em G A) : Monotone x.translate

/-- Core emitter theorem yielding the BT lattice structure (except
the metric identification). -/
class EmCoreTheorem : Prop where
  core {K : LabelKit} (G : Geo K) [Control G] [Split G] : EmCore G

attribute [instance] EmCoreTheorem.core

namespace Em

variable {G : Geo K} [EmCore G] {A L Q B : ALab K} (f : Flag A L Q)

/-- Quotient grade as emitter. -/
def quot (x : Em G L) : Em G Q :=
  ⟨_, (EmCore.cap f x).1, EmCore.quot_test f x (g := .id _) (EmCore.quot_arrow f x)⟩

/-- Kernel grade as emitter. -/
def ker (x : Em G L) : Em G A :=
  ⟨_, (EmCore.cap f x).2, EmCore.ker_test f x (g := .id _) (EmCore.ker_arrow f x)⟩

@[simp] theorem state_quot (x : Em G L) : (x.quot f).state = f.quot x.state := rfl
@[simp] theorem state_ker (x : Em G L) : (x.ker f).state = f.ker x.state := rfl

/-- Grading a split input. -/
theorem quot_ker_of_push (x : Em G L) (q : Em G Q) (k : Em G A)
    (h : push f.coord x.state = q.state ⊗ₑ k.state) :
    x.quot f = q ∧ x.ker f = k := by
  constructor <;> apply ext
  · rw [state_quot, Flag.quot, h, EmCore.grade_tens]
  · rw [state_ker, Flag.ker, h, EmCore.grade_tens]

theorem emit_quot (x : Em G L) : Emit Q f.p.toMap x.state (x.quot f).state :=
  EmCore.quot_arrow f x

theorem ker_emit (x : Em G L) : Emit L f.i.toMap (x.ker f).state x.state :=
  EmCore.ker_arrow f x

theorem emit_quot_iff (x : Em G L) (g : Q.Hom B) (y : State G B.lab) :
    Emit B g.toMap (x.quot f).state y ↔ Emit B (g.toMap.comp f.p.toMap) x.state y :=
  ⟨fun h => (x.emit_quot f).trans h, EmCore.quot_test f x⟩

theorem emit_ker_iff {J : Lab K} (x : Em G L) (g : Map J A.lab) (y : State G J) :
    Emit A g y (x.ker f).state ↔ Emit L (f.i.toMap.comp g) y x.state :=
  ⟨fun h => h.trans (x.ker_emit f), EmCore.ker_test f x⟩

theorem le_quot {x : Em G L} {y : Em G Q} :
    y ≤ x.quot f ↔ Emit Q f.p.toMap x.state y.state :=
  emit_quot_iff f x (.id Q) _

theorem ker_le {x : Em G L} {y : Em G A} :
    x.ker f ≤ y ↔ Emit L f.i.toMap y.state x.state :=
  emit_ker_iff f x (.id _) _

theorem quot_mono {x y : Em G L} (h : x ≤ y) : x.quot f ≤ y.quot f :=
  (le_quot f).mpr (Emit.trans (le_def.mp h) (x.emit_quot f))

theorem ker_mono {x y : Em G L} (h : x ≤ y) : x.ker f ≤ y.ker f :=
  (ker_le f).mpr ((y.ker_emit f).trans_id h)

theorem quot_ker_c (t : ℝ) :
    (c G L t).quot f = c G Q t ∧ (c G L t).ker f = c G A t := by
  apply quot_ker_of_push
  simp only [state_c, push_anchor]
  exact anchor_prod ..

@[simp] theorem quot_c (t : ℝ) : (c G L t).quot f = c G Q t :=
  (quot_ker_c f t).1
@[simp] theorem ker_c (t : ℝ) : (c G L t).ker f = c G A t :=
  (quot_ker_c f t).2

theorem quot_translate (x : Em G L) (t : ℝ) :
    (x.translate t).quot f = (x.quot f).translate t := by
  apply eq_of_forall_le_iff
  intro y
  rw [le_quot, ← translate_le_translate (-t), translate_translate,
    add_neg_cancel, translate_zero, le_quot, ← emit_warm_iff (-t),
    state_translate, warm_neg]
  rfl

theorem ker_translate (x : Em G L) (t : ℝ) :
    (x.translate t).ker f = (x.ker f).translate t := by
  apply eq_of_forall_ge_iff
  intro y
  rw [ker_le, ← translate_le_translate (-t), translate_translate,
    add_neg_cancel, translate_zero, ker_le, ← emit_warm_iff (-t),
    state_translate, warm_neg]
  rfl

theorem lon_quot_add_ker (x : Em G L) :
    lon (x.quot f).state + lon (x.ker f).state = lon x.state :=
  EmCore.lon_grade f x

theorem dist_quot_ker (x y : Em G L) :
    dist (x.quot f) (y.quot f) ^ 2 + dist (x.ker f) (y.ker f) ^ 2 ≤ dist x y ^ 2 :=
  EmCore.dist_grade f x y

end Em
end OAI.NumberTheory.Langlands.EN
