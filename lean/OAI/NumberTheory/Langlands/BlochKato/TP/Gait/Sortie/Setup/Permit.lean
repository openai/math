module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie.Setup
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie.Setup.Temperature
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.EntryDay

/-!
# Checking Echo's requirements for the track
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Scale Studio Wing Echo
open scoped Low

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {J : Type}

namespace Setup
variable (s : Setup K I J) {A : Aura K}

private lemma fort_draw : Draw s.fort s.track.vr := by
  have gl := s.d.draw_Gleam s.money_draw
  change Draw s.fort (fun n _ => rect (s.d.fort s.r s.x s.y s.l.e n))
  simp only [Desk.fort, map_add, rect_single]
  exact (((s.d.draw_base I).add
    (((HB.draw_natScale.pow 5).stamp s.d.S).mark s.x)).add (gl.mark s.x)).add (gl.mark s.y)

private lemma chute_draw : Draw s.chute s.track.gr := by
  change Draw s.chute (fun n _ => rect (s.d.chute s.r s.x s.y s.l.e s.h n))
  simp only [Desk.chute, map_sub, rect_single]
  exact s.fort_draw.sub ((draw_Glow K ((HB.draw_natCast s.h).add (HB.draw_natScale.pow 5))).mark s.x)

lemma track_ok (e : A.b = s.d.b) : s.track.OK s.r A := by
  have eq : A.hbed I = s.bed A.P := by rw [Aura.hbed, e]
  have tab {a : HD I K} {f} (h : a.2 = 0) (hw : ∀ i, 0 ≤ (s.bed A.P).w a i)
      (d : Draw a f) : A.Tableau a f := by
    refine ⟨h, ⟨fun r => ?_, ?_⟩, d⟩
    · rw [h]
      exact (A.hbar I).null.zero_mem
    · change ∀ i, 0 ≤ (A.hbed I).w a i
      rw [eq]
      exact hw
  exact {
    toOK := s.dial_ok
    aTab := s.valid.tableau_sky e _ (reach_nonneg I) (reach_draw I)
    bTab := s.valid.tableau_sky e _ (reach_nonneg I) (reach_draw I)
    gTab := tab s.chute_rect (s.chute_nn _) s.chute_draw
    wTab := tab s.chute_rect (s.chute_nn _) s.chute_draw
    vTab := tab s.fort_rect (s.fort_nn _) s.fort_draw
    gHot := by rw [eq]; exact s.chute_hot _
    wHot := by rw [eq]; exact s.chute_hot _
    aPay := s.pay_a
    bPay := s.pay_b
    gPay := s.chute_pay
    wPay := s.chute_pay
    room := ⟨s.span, s.span_draw, by
      rw [eq]
      exact ⟨s.money_span.trans (s.fort_x _), s.money_span.trans (s.fort_y _)⟩⟩
  }

end Setup

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie
