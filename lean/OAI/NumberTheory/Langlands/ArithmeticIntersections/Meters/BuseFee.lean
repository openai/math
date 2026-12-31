module

public import OAI.NumberTheory.Langlands.EN.HeatOps

/-!
# Busemann values read from heat formulas
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open EN

variable {K : LabelKit} {G : Geo K} {A B : Lab K} {t : ℝ}

lemma entropy_of_heats {x} {u : State G A} {v : State G B} (ht : 0 ≤ t)
    (h : heat (.snd A B) x t = u ⊗ₑ warm v t) :
    entropy (.snd A B) x = -lon v := by
  rw [← heat_snd u v ht] at h
  have hh := congrArg (entropy (.snd A B)) h
  rw [entropy_heat _ _ ht,entropy_heat _ _ ht,entropy_snd] at hh
  linarith only [hh]

lemma entropy_of_cat {x} {u : State G A} (ht : 0 ≤ t)
    (h : heat (.snd A B) x t = u ⊗ₑ anchor G B t) :
    entropy (.snd A B) x = 0 := by
  simpa using entropy_of_heats (A := A) (B := B) (x := x) (u := u) (v := 0)
    ht h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
