module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Screen
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Conclusion
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.KernelView
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Thermal
public import OAI.NumberTheory.Langlands.BlochKato.TP.WingArcs

/-!
# Physical test conclusion at depth
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open scoped NNReal
open FIN Studio CMP Local Festival.Hyp Lab Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I] {F : Festival A p I}
  (h : F.Hyp) (b : Board) (D : ℝ≥0)

local notation "Q" => F.bench b D

open Crown Scale

abbrev Syllabus (F : Festival A p I) :=
  School F.B (F.wing.arcs F.ρ) F.ink F.v F.h F.J

abbrev night (h : F.Hyp) : ↥F.S := ⟨_,h.infinity⟩

structure Shown [PeriodRings] (T : Zoom A.E) (w : VPlace)
    (t t' : ℝ≥0) (le : t ≤ t') : Prop where
  screen : Nonempty (Screen h b D w t t' le)
  school : Syllabus F
  pitch : Notes.Pitch (F.wing.arcs F.ρ) F.v (night h)
  optic : Optic p T (height p)
  small : school.Small
  iceThin : (ice (Q)).Thin p
  display (s : Screen h b D w t t' le) :
    ∃ f : Projection h b D, s.Prints f ∧
      school.Conclusion (X := ice (Q)) (night h) T (height p)
        (kiln T (Q) w t t' le) (heat T (Q)).q f

variable {h b D}

/-- In particular the PP test has the incidence counting-kernel property. -/
lemma Shown.counted [PeriodRings] {T : Zoom A.E} {w : VPlace}
    {t t' : ℝ≥0} {le : t ≤ t'} (s : Shown h b D T w t t' le) :
    Counted T (height p) p ((Q).mill w t t' le) (kiln T (Q) w t t' le) := by
  obtain ⟨_,prints,story⟩ := s.display s.screen.some
  obtain ⟨portrait⟩ := story.exists_portrait
  exact prints.counts.counted s.optic s.small.papers portrait.descends

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
