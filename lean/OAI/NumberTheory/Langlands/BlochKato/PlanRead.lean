module

public import OAI.NumberTheory.Langlands.BlochKato.EngineCore

/-! # Beam readings of the parts of a plan -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {X : Geo finiteKit} {R : Remote B X} {A : Lab finiteKit} {P : Plan R A}

namespace Script

variable (s : Script B.D A)

lemma rel_relOnly_read : s.relOnly.rel = s.rel := by
  funext z a b; simp only [rel, relOnly, Surface.age_rel]

lemma axis_relOnly_read : s.relOnly.axis = 0 := by
  funext i p z a b; simp [axis, relOnly]

lemma rel_axisOnly_read (i) : (s.axisOnly i).rel = 0 := by
  funext z a b; simp [rel, axisOnly]

lemma axis_axisOnly_read (i j) :
    (s.axisOnly i).axis j = if j = i then s.axis i else 0 := by
  funext p z a b
  split
  · subst j; simp [axis, axisOnly]
  · rename_i h; simp [axis, axisOnly, h]

lemma rel_add_read (t) : (s+t).rel = s.rel + t.rel := by
  funext z a b; simp [rel]

lemma axis_add_read (t) : (s+t).axis = s.axis + t.axis := by
  funext i p z a b; simp [axis]

end Script

namespace Plan.Valid

variable (h : P.Valid)
include h

lemma axis_rel : P.rel.axis = 0 := by rw [← h.relOnly, Script.axis_relOnly_read]

lemma rel_axis (i k) : (P.axis i k).rel = 0 := by rw [← h.axisOnly i k, Script.rel_axisOnly_read]

lemma off {i j} (ne : j ≠ i) (k) : (P.axis i k).axis j = 0 := by
  rw [← h.axisOnly i k, Script.axis_axisOnly_read, ite_eq_right ne]

lemma cell_rel (k) : (P.cell k).s.rel = P.rel.rel := by
  simp only [cell, Script.rel_add_read, h.rel_axis, add_zero]

lemma cell_axis (k i) : (P.cell k).s.axis i = (P.axis i (P.key i k)).axis i := by
  simp only [cell, Script.axis_add_read, h.axis_rel, zero_add, Pi.add_apply]
  cases i
  · rw [h.off (by decide : false ≠ true), add_zero]; rfl
  · rw [h.off (by decide : true ≠ false), zero_add]; rfl

end Plan.Valid

namespace Engine

open Analysis.Langlands

open _root_.MeasureTheory TimeGroup

lemma CoreLaw.read {E : Engine B} {P : Plan E.remote A} (h : E.CoreLaw) (hp : P.Valid) (i x) :
    E.ordinary P i x =
      (∫ z, (if i then Age.u z else 1) * E.Jrel P.rel x z ∂kappa G) +
      (P.L i).avg (fun k => ∑ᶠ q, ∫ z, E.Jaxis i (P.axis i k) x q z ∂phaseMeasure G q) := by
  have zr (k z) : E.Jrel (P.axis i k) x z = 0 := by
    rw [Jrel, hp.rel_axis]; exact h.rel.zero_right ..
  have za (q z) : E.Jaxis i P.rel x q z = 0 := by
    rw [Jaxis, hp.axis_rel]; exact (h.axis i q).zero_right ..
  simp [ordinary, value, zr, za]

end Engine
lemma Lottery.abs_avg_le (L : Lottery) {f : L → ℝ} {c : ℝ} (h : ∀ k, |f k| ≤ c) :
    |L.avg f| ≤ c :=
  abs_le.mpr ⟨(L.avg_const _).symm.le.trans (L.avg_le fun k => (abs_le.mp (h k)).1),
    (L.avg_le fun k => (abs_le.mp (h k)).2).trans (L.avg_const _).le⟩

end OAI.NumberTheory.Langlands.BlochKato
