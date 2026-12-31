module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Canopy
public import OAI.NumberTheory.Langlands.Degree.RegularCut

/-! Small-enlargement lemma in terms of degree energy. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.HS.Canopy

open MeasureTheory Set
open scoped ENNReal

universe u

/-- Call integral formula. -/
def Formula : Prop :=
  ∀ {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L] (D : Degree L),
    D.energy = 2 * ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (both D t)

variable {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L] {D : Degree L} {x y : L}

namespace Formula

variable (h : Formula.{u})

include h

lemma energy {B : ℝ} (hb : 0 ≤ B) :
    Cap D B ↔ D.energy ≤ ENNReal.ofReal B := by rw [cap_iff hb, h]

lemma slice {B : ℝ} (hb : 0 ≤ B) (hxy : x ≤ y) (hx : D x ≠ ⊥) (hy : D y ≠ ⊥) :
    Cap (D.slice hxy hx hy) B ↔ D.sliceEnergy hxy ≤ ENNReal.ofReal B := by
  rw [h.energy hb, D.sliceEnergy_eq _ hx hy, D.slice'_eq _ hx hy]

lemma finite : (∃ B, Cap D B) ↔ D.hn.L2 := by
  rw [← D.energy_lt_top]
  constructor
  · rintro ⟨B,hB⟩
    have hb : 0 ≤ B := by simpa using hB 0 le_rfl
    exact ((h.energy hb).mp hB).trans_lt ENNReal.ofReal_lt_top
  · intro hf
    exact ⟨_, (h.energy ENNReal.toReal_nonneg).mpr (ENNReal.ofReal_toReal hf.ne).ge⟩

lemma regular :
    D.Regular x ↔ ∃ hx : D x ≠ ⊥, (∃ B, Cap (D.low hx) B) ∧ ∃ B, Cap (D.high hx) B := by
  constructor
  · intro hx
    refine ⟨hx.finite,h.finite.mpr ?_, h.finite.mpr ?_⟩
    · unfold Degree.low
      rw [← D.slice'_eq]
      exact hx.low
    · unfold Degree.high
      rw [← D.slice'_eq]
      exact hx.high
  · rintro ⟨hx,hl,hh⟩
    constructor
    · exact hx
    · rw [D.slice'_eq _ D.bot_ne_bot hx]
      exact h.finite.mp hl
    · rw [D.slice'_eq _ hx D.top_ne_bot]
      exact h.finite.mp hh

lemma regular_join_approx (hx : D.Regular x) (hy : D.Regular y) {ε : ℝ} (he : 0 < ε) :
    ∃ z, D.Regular z ∧ x ≤ z ∧ y ≤ z ∧ rk z ≤ rk (x ⊔ y) + ε := by
  obtain ⟨fx,⟨_,lx⟩,_,ux⟩ := h.regular.mp hx
  obtain ⟨fy,⟨_,ly⟩,_⟩ := h.regular.mp hy
  obtain ⟨z,fz,le,hr,lz,uz⟩ := join fx fy lx ux ly he
  exact ⟨z,h.regular.mpr ⟨fz,lz,uz⟩,le_sup_left.trans le,le_sup_right.trans le,
    sub_le_iff_le_add'.mp hr.le⟩

end Formula

end OAI.NumberTheory.Langlands.BlochKato.HS.Canopy
