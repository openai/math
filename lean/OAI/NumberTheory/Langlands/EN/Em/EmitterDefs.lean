module

public import OAI.NumberTheory.Langlands.EN.CapDefs
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Emitters

The basic definition from Paper 7, wave-entropy, EN2.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

variable {K : LabelKit} {G : Geo K} {A : ALab K}

/-- A bounded-temperature state emitting to itself. -/
structure Em (G : Geo K) (A : ALab K) where
  state : State G A.lab
  capped : Capped A state
  emits : Emits A state state

namespace Em

@[ext]
theorem ext {x y : Em G A} (h : x.state = y.state) : x = y := by
  cases x; cases y
  cases h
  rfl

theorem state_injective : Function.Injective (Em.state (G := G) (A := A)) :=
  fun _ _ => ext

/-- Distance is always the actual state distance. -/
instance : MetricSpace (Em G A) :=
  MetricSpace.induced _ state_injective inferInstance

@[simp] theorem dist_state (x y : Em G A) : dist x.state y.state = dist x y := rfl

/-- Emitter order (soon shown to be a partial order). -/
instance : LE (Em G A) where
  le x y := Emits A y.state x.state

theorem le_def {x y : Em G A} : x ≤ y ↔ Emits A y.state x.state := Iff.rfl

theorem emits_anchor (G : Geo K) (A : ALab K) {a b : ℝ} (h : a ≤ b) :
    Emits A (anchor G _ b) (anchor G _ a) :=
  G.anchor_control (shear A (.id _)) (fun _ _ => rfl) b a h

/-- Anchor emitter. -/
def c (G : Geo K) (A : ALab K) (t : ℝ) : Em G A :=
  have e := emits_anchor G A (le_refl t)
  ⟨anchor G _ t, ⟨t, t, le_rfl, e, e⟩, e⟩

@[simp] theorem state_c (G : Geo K) (A : ALab K) (t : ℝ) :
    (c G A t).state = anchor G _ t := rfl

theorem c_le_c (G : Geo K) (A : ALab K) {a b : ℝ} (h : a ≤ b) : c G A a ≤ c G A b :=
  emits_anchor G A h

theorem caps_iff (x : Em G A) (a b : ℝ) :
    Caps A x.state a b ↔ a ≤ b ∧ c G A a ≤ x ∧ x ≤ c G A b :=
  ⟨fun h => ⟨h.le, h.low, h.high⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

instance : Nonempty (Em G A) := ⟨c G A 0⟩

end Em

end OAI.NumberTheory.Langlands.EN
