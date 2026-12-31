module

public import OAI.NumberTheory.Langlands.EN.Em.EmitterDefs
public import OAI.NumberTheory.Langlands.EN.CapBasic
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Emitter order and translations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Em

variable {K : LabelKit} {G : Geo K} {A : ALab K}

instance : PartialOrder (Em G A) where
  le_refl x := x.emits
  le_trans _ _ _ h k := Emits.trans k h
  le_antisymm _ _ h k := ext (Emits.antisymm k h)

theorem isEven (x : Em G A) : IsEven A x.state :=
  Emits.isEven x.emits

instance : Zero (Em G A) where
  zero := ⟨0, (caps_zero G A).capped, emits_zero G A⟩

@[simp] theorem state_zero (G : Geo K) (A : ALab K) : (0 : Em G A).state = 0 := rfl

@[simp] theorem c_zero (G : Geo K) (A : ALab K) : c G A 0 = 0 :=
  ext (anchor_zero ..)

theorem isometry_state : Isometry (Em.state (G := G) (A := A)) :=
  fun _ _ => rfl

@[simp] theorem pairing_state (x y : Em G A) : pairing x.state y.state = pairing x y := rfl

/-- An emitter lies in a scalar interval. -/
theorem bounded (x : Em G A) : ∃ l u, l ≤ u ∧ c G A l ≤ x ∧ x ≤ c G A u := by
  obtain ⟨_, _, h⟩ := x.capped
  exact ⟨_, _, (x.caps_iff ..).mp h⟩

/-- Translated emitter. This gives the BT shift. -/
def translate (x : Em G A) (t : ℝ) : Em G A :=
  ⟨warm x.state t, x.capped.warm t, x.emits.warm t⟩

@[simp] theorem state_translate (x : Em G A) (t : ℝ) : (x.translate t).state = warm x.state t :=
  rfl

@[simp] theorem translate_zero (x : Em G A) : x.translate 0 = x :=
  ext (warm_zero _)

theorem translate_translate (x : Em G A) (s t : ℝ) :
    (x.translate s).translate t = x.translate (s+t) :=
  ext (warm_warm ..)

theorem translate_origin (G : Geo K) (A : ALab K) (t : ℝ) :
    (0 : Em G A).translate t = c G A t := rfl

theorem translate_c (G : Geo K) (A : ALab K) (s t : ℝ) :
    (c G A s).translate t = c G A (s+t) :=
  ext (warm_anchor ..)

@[simp] theorem translate_le_translate {x y : Em G A} (t : ℝ) :
    x.translate t ≤ y.translate t ↔ x ≤ y :=
  emit_warm_iff t

end OAI.NumberTheory.Langlands.EN.Em
