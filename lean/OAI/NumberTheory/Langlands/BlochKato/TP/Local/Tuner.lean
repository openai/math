module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Pins
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack

/-! Pins at arbitrary place, including a distinguished one with clock-normalized scale. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open Studio

structure Tuner where
  v : Place ℚ
  gain : ℝ
  pos : 0 < gain
  arrow : ℝ →+o Pin
  eq_arrow (t) : arrow t = (t * gain) • Pin.base v

variable (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

def Tuner.trig (u : Tuner) (x : ℕ) : ℝ →+o Paint K :=
  (tack K x).comp u.arrow

lemma Tuner.trig_eq (u : Tuner) (x t) :
    u.trig K x t = tack K x ((t * u.gain) • Pin.base u.v) :=
  congrArg (tack K x) (u.eq_arrow t)

def tuner (p : ℕ) [Fact p.Prime] : Tuner where
  v := (rat p).toPlace
  gain := Real.log p
  pos := Ray.logFact.out
  arrow := Spot.tick (⊤ : Spot p)
  eq_arrow t := by simp [Spot.tick_apply]

def Tuner.pure (v : Place ℚ) : Tuner where
  v := v
  gain := 1
  pos := one_pos
  arrow :=
    { toFun := fun t => t • Pin.base v
      map_add' := fun _ _ => add_smul ..
      map_zero' := zero_smul ..
      monotone' := by
        intro t s h x
        exact mul_le_mul_of_nonneg_right h (Pin.base_nonneg _ _)}
  eq_arrow _ := by rw [mul_one]; rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
