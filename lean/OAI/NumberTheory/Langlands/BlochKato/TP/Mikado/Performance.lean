module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Production
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Shown
import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Lens
import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Wing

/-!
# Screen projections give the arithmetic portrait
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
open scoped ENNReal

variable [PeriodRings] (T : Zoom A.E)
  (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t')

local notation "M" => Bench.mill Q w t t' le
local notation "k" => height p
local notation "α" => F.wing.arcs F.ρ
local notation "H" => kiln T (Q) w t t' le
local notation "q" => Vial.q (heat T (Q))

omit [PeriodRings] in
private lemma test_eq (s : Screen h b D w t t' le) :
    test T k ((M).blade s.ready.t_cart) = H := by
  have bond : (Q).Bond w t t' le := s.ready.t_cart
  have eq (n) : (Q).band w t t' le n = (((M).blade bond).stage n).K :=
    dite_eq_left bond
  unfold test Point.Transfer.grindstone kiln
  rw [T.hilt_K]
  rw [funext eq]
  rfl

theorem with_production (prod : Production h b D w t t' le)
    (sky : F.B.Sky)
    (rate : F.B.rate F.S F.h F.v F.ink F.J = (α).height + ((α).plus : ℝ))
    (pitch : Notes.Pitch α F.v (night h))
    (sat : T.target.length H = ((α).height : ℝ≥0∞) + (α).plus)
    (sat_day : T.target.length ((H).map q) = (α).height) :
    Shown h b D T w t t' le := by
  have r : Syllabus F :=
    ⟨h.checked.toOperates, sky, h.scene, h.ink, fits _ _ h.v_p, h.cardS,
      Finset.card_pos.mp (by rw [h.card]; decide)⟩
  have d := zoom_optic (p := p) T
  have m := School.small r h.checked h.card.ge
  refine ⟨prod.screen,r,pitch,d,m,prod.screen.some.ready.valid.T,fun s => ?_⟩
  obtain ⟨f,qf,pr⟩ := prod.projects s
  refine ⟨f,pr,?_⟩
  rw [← test_eq h b D T w t t' le s] at sat sat_day ⊢
  exact School.conclusion (r := r) d m s.ready.valid prod.thin
    (Q).raze pitch f pr.counts.cover qf rate sat sat_day

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
