module

public import OAI.NumberTheory.BSD.C02.Courier.Cart
public import OAI.NumberTheory.RankCircuits.Momentum.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open RankCircuits Momentum MeasureTheory

/-- Profile with finite cost. Only positive parts enter; no measurability or
bounds required on negative inputs. -/
abbrev Costed (u : Plane → ℝ) := Integrable (fun q => (u q)⁺) (Λ Plane)

theorem Costed.zero : Costed 0 := by
  simp [Costed]

theorem Costed.integrable {u} (hu : Costed u) : Integrable (fun q => (u q)⁺) (Λ Plane) := hu

theorem Costed.posPart {u} (hu : Costed u) : Costed (fun q => (u q)⁺) :=
  hu.pos_part

theorem Costed.sup {u v} (hu : Costed u) (hv : Costed v) : Costed (u ⊔ v) := by
  apply (hu.integrable.sup hv).congr
  filter_upwards with q
  have h := sup_sup_sup_comm (u q) 0 (v q) 0
  rw [sup_idem] at h
  exact h

theorem Costed.inf {u v} (hu : Costed u) (hv : Costed v) : Costed (u ⊓ v) := by
  apply (hu.integrable.inf hv).congr
  filter_upwards with q
  exact (sup_inf_right (u q) (v q) 0).symm

theorem Costed.indicator {u} (hu : Costed u) {s : Set Plane} (hs : MeasurableSet s) :
    Costed (s.indicator u) := by
  apply (hu.integrable.indicator hs).congr
  filter_upwards with q
  by_cases h : q ∈ s <;> simp [h]

end OAI.NumberTheory.BSD.C02
