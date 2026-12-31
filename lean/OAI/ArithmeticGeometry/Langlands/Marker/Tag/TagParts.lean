module

public import OAI.ArithmeticGeometry.Langlands.Marker.Tag.TagTone
public import OAI.ArithmeticGeometry.Langlands.Marker.Tag.Amp
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.EN.ThermoMetric

/-!
# Tag tone coordinate formulas
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.Marker.Tag

open NumberTheory.Langlands

open BlochKato EN Lab

variable {ι R : Type} [Finite ι] [AddCommGroup R] [Finite R]
  {u : Tag ι R} {a : ℝ}

/-- Tag as signed temperatures in any adapted coordinates. -/
lemma tone_eq_parts {κ : Type} [Fintype κ] {L : κ → Lab finiteKit}
    (p : Parts (.ofFinite (ι → R)) L) (s t : Set κ)
    [DecidablePred (· ∈ s)] [DecidablePred (· ∈ t)]
    (hs : ∀ x y : ι → R, x - y ∈ u.S ↔ ∀ i ∈ s, p.get i x = p.get i y)
    (ht : ∀ x y : ι → R, x - y ∈ u.T ↔ ∀ i ∈ t, p.get i x = p.get i y)
    (ha : 0 ≤ a) :
    u.tone a = Tone.ofParts p (fun i => if i ∈ t then a else if i ∈ s then 0 else -a) := by
  funext x y
  rw [tone]
  by_cases hxy : x = y
  · rw [ite_eq_left hxy, hxy, Tone.ofParts_self]
  rw [ite_eq_right hxy]
  by_cases ht' : ∃ i ∈ t, p.get i x ≠ p.get i y
  · obtain ⟨i,hi,hne⟩ := ht'
    rw [ite_eq_left (fun h => hne ((ht _ _).mp h i hi))]
    refine le_antisymm ?_ ((Tone.ofParts_le _ _ hxy).mpr ?_)

    · exact le_trans (le_of_eq (by rw [ite_eq_left hi])) (Tone.le_ofParts p _ hne)
    · intro j _
      split_ifs <;> linarith
  push Not at ht'
  rw [ite_eq_right (not_not.mpr ((ht _ _).mpr ht'))]
  by_cases hs' : ∃ i ∈ s, p.get i x ≠ p.get i y
  · obtain ⟨i,hi,hne⟩ := hs'
    rw [ite_eq_left (fun h => hne ((hs _ _).mp h i hi))]
    refine le_antisymm ?_ ((Tone.ofParts_le _ _ hxy).mpr ?_)
    · refine le_trans ?_ (Tone.le_ofParts p _ hne)
      rw [ite_eq_right (fun h => hne (ht' i h)), ite_eq_left hi]
    · intro j hj
      rw [ite_eq_right (fun h => hj (ht' j h))]
      split_ifs <;> linarith
  push Not at hs'
  rw [ite_eq_right (not_not.mpr ((hs _ _).mpr hs'))]
  symm
  obtain ⟨i,hi,h⟩ := Tone.ofParts_eq p (fun i => if i ∈ t then a else if i ∈ s then 0 else -a) hxy
  rw [h, ite_eq_right (fun h => hi (ht' i h)), ite_eq_right (fun h => hi (hs' i h))]

lemma good_tone (u : Tag ι R) (ha : 0 ≤ a) : (u.tone a).Good := by
  classical
  obtain ⟨p,hs,ht⟩ := CosetPlate.exists_two u.S u.T
  rw [tone_eq_parts p.parts _ _ hs ht ha]
  exact Tone.good_ofParts ..

lemma tone_state (G : Geo finiteKit) (hu : u.Valid) (ha : 0 ≤ a) :
    (u.tone a).state G = u.temp G a := by
  classical
  obtain ⟨p,hs,ht⟩ := CosetPlate.exists_two u.S u.T
  rw [tone_eq_parts p.parts _ _ hs ht ha, Tone.state_ofParts, temp,
    thermo_parts G _ _ p.parts _ _ hs ht (p.anti hu) ha]

end OAI.ArithmeticGeometry.Langlands.Marker.Tag
