module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sector

/-!
# Wavelength projectors

The projector onto a clopen of the places on the root axis. Specified
uniquely on a finite band by its reaction to increasing that sheet
at the same clopen (the projector is killed) and at the complement
(precomposing has no effect).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Raw
open P2 P4
open TopologicalSpace

variable {C : Context}

/-- Clopens of the absolute-place fiber. -/
abbrev Zones (v : Place ℚ) := Clopens (PlaceOver v)

/-- Increase the sheet on axis i at a zone, by duration t. -/
structure Beam (D E : Sheet C) (i : ℝ) {v : Place ℚ} (U : Zones v) (t : ℝ) : Prop where
  nn : 0 ≤ t
  center : E i = D i + t • Pole.sector v U
  off : ∀ j, j ≠ i → E j = D j

section
variable {D E : Sheet C} {v : Place ℚ} {U : Zones v} {i t : ℝ} {a : Spokes}

lemma Beam.le (h : Beam D E i U t) : D ≤ E := by
  intro j
  obtain rfl|n := eq_or_ne j i
  · rw [h.center]
    exact le_add_of_nonneg_right (smul_nonneg h.nn (Pole.sector_nonneg _ _))
  rw [h.off j n]

lemma exists_beam (D : Sheet C) (hi : i ∈ C.model.axes)
    (U : Zones v) (ht : 0 ≤ t) : ∃ E, Beam D E i U t := by
  have hp : 0 < (D i + t • Pole.sector v U).width :=
    (D.pos i).trans_le (Pole.strictMono_width.monotone <|
      le_add_of_nonneg_right (smul_nonneg ht (Pole.sector_nonneg _ _)))
  exact ⟨D.update hi hp,ht,by simp,fun j n => by simp [n]⟩

namespace Sheet

abbrev shine (d : D ≤ E) (h : Valid C a) (M : FAb) (v : Place ℚ) (k l : ℝ) :
    ((D.wide a M).band v).B k l ⟶ ((E.wide a M).band v).B k l :=
  have s := (show Pass D E a a from ⟨d,le_rfl,h,h⟩).strict rfl M v
  ((D.shift E a a M).localMap v).app (s.refl k) (s.refl l)

end Sheet
end

namespace Sheet
variable (D : Sheet C) (a : Spokes) (M : FAb) (v : Place ℚ) (U : Zones v)

structure Detects (k l : ℝ) (x : ((D.wide a M).band v).B k l ⟶
    ((D.wide a M).band v).B k l) : Prop where
  dark (h : Valid C a) {E t} (inc : Beam D E a.root U t) (ht : l-k ≤ t) :
    x ≫ shine inc.le h M v k l = 0
  light (h : Valid C a) {E t} (inc : Beam D E a.root Uᶜ t) (ht : l-k ≤ t) :
    x ≫ shine inc.le h M v k l = shine inc.le h M v k l

variable (k l : ℝ)

/-- Choosing a strict band endomorphism satisfying detection. -/
def retina : { x : (D.wide a M).band v ⟶ (D.wide a M).band v // x.Fits 1 } :=
  @Classical.epsilon _ ⟨⟨𝟙 _, .id _⟩⟩ fun x =>
    ∀ k l, D.Detects a M v U k l (x.val.app (x.property.refl k) (x.property.refl l))

def eye : (D.wide a M).band v ⟶ (D.wide a M).band v :=
  (D.retina a M v U).val

lemma eye_fits : (D.eye a M v U).Fits 1 := (D.retina a M v U).property

/-- Projector on the finite band. -/
abbrev shade :=
  (D.eye a M v U).app ((D.eye_fits a M v U).refl k) ((D.eye_fits a M v U).refl l)

@[reassoc]
lemma shade_tr {k l k' l' : ℝ} (hk : k' ≤ k) (hl : l' ≤ l) :
    D.shade a M v U k l ≫ ((D.wide a M).band v).tr hk hl =
      ((D.wide a M).band v).tr hk hl ≫ D.shade a M v U k' l' := by
  simp [shade]

lemma detects_of_exists
    (hex : ∃ x : (D.wide a M).band v ⟶ (D.wide a M).band v,
      ∃ h : x.Fits 1, ∀ i j,
        D.Detects a M v U i j (x.app (h.refl i) (h.refl j))) :
    D.Detects a M v U k l (D.shade a M v U k l) := by
  obtain ⟨x,h,y⟩ := hex
  have ex : ∃ x : { x : (D.wide a M).band v ⟶ (D.wide a M).band v // x.Fits 1 },
      ∀ i j, D.Detects a M v U i j (x.val.app (x.property.refl i) (x.property.refl j)) :=
    ⟨⟨x,h⟩,y⟩
  exact Classical.epsilon_spec ex k l

end Sheet
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
