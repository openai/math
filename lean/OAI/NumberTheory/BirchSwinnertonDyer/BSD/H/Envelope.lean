module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Lam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.ImplBase

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' Λ'' A : Type}

variable [Finite Λ] [Nonempty Λ]

/-- Move a sensor one unit forward and simultaneously shave the tents by `z i`.
Compare to original at zero plus a bare copy. -/
lemma price_sensor_move (c : Channel F) (W : Config F Λ) (f : Λ → A)
    (s : Sensor F A) (z : s.I → ℝ) (r : ℝ≥0) (hr : 0 < r) (hz : ∀ i, 0 ≤ z i)
    (hx : ∀ i, -(z i) / (r : ℝ) ∈ (s.band i).interval) :
    let y := Base.place s.axis.val
    let s' := {s with band := fun i => (s.band i).grow (-(z i) / r)}
    price c ((⟨_, f, .ink s'⟩, ⟨y,r⟩) ::ₘ W) ≤
      price c (.record y f ::ₘ (⟨_, f, .ink s⟩, ⟨0,r⟩) ::ₘ W) +
        ∑ i, (s.band i).spread (z i) := by
  exact price_sensor_move_impl c W f s z r hr hz hx

lemma price_sensor_move0 (c : Channel F) (W : Config F Λ) (f : Λ → A)
    (s : Sensor F A) (r : ℝ≥0) (hr : 0 < r) :
    let y := Base.place s.axis.val
    price c ((⟨_, f, .ink s⟩, ⟨y,r⟩) ::ₘ W) ≤
      price c (.record y f ::ₘ (⟨_, f, .ink s⟩, ⟨0,r⟩) ::ₘ W) +
        ∑ i, (s.band i).len := by
  simpa using price_sensor_move c W f s (fun _ => 0) r hr (fun _ => le_rfl)
    (by simp [Band.zero_mem])

lemma price_sensor_move1 (c : Channel F) (W : Config F Λ) (f : Λ → A)
    (s : Sensor F A) (i : s.I) (z : ℝ) (r : ℝ≥0) (hr : 0 < r) (hz : 0 ≤ z)
    (hx : -z / (r : ℝ) ∈ (s.band i).interval) :
    let y := Base.place s.axis.val
    price c ((⟨_, f, .ink (s.grow i (-z / r))⟩, ⟨y,r⟩) ::ₘ W) ≤
      price c (.record y f ::ₘ (⟨_, f, .ink s⟩, ⟨0,r⟩) ::ₘ W) +
        ((s.band i).spread z - (s.band i).len + ∑ j, (s.band j).len) := by
  classical
  let zz j := if j = i then z else 0
  have h := price_sensor_move c W f s zz r hr
    (by simp only [zz]; intro; split <;> positivity)
    (fun j => by by_cases e : j = i <;> simp [zz, e, hx, Band.zero_mem])
  have e₁ : (fun j => (s.band j).grow (-zz j / r)) =
      Function.update s.band i ((s.band i).grow (-z / r)) := by
    funext j
    by_cases e : j = i <;> simp [zz,e]
  have e₂ : ∑ j, (s.band j).spread (zz j) =
      (s.band i).spread z - (s.band i).len + ∑ j, (s.band j).len := by
    rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [zz]
    · intro j _ h
      simp [zz,h]
    · simp
  rw [e₁,e₂] at h
  exact h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
