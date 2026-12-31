module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Vibrato.FrameVibrato
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Pins

/-!
# Vibrato guards on timers and spot cells
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Vibrato

open Local
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {R : Type} [Ring R]
  {A : Fabric R (Paint K)} {i j : ℕ} {e : Seam K} {l h b t : ℝ}
  (p : ℕ) [Fact p.Prime]

private lemma logp : logPrime (rat p).p = Real.log p := by
  erw [rat, FinPlace.p_ratEquiv_symm]; rfl

lemma cell (hv : A.Vibrato) (ne : i ≠ j) (he : e.Sash l h b)
    {F : GField} {σ : F.G} (hue : e.MonoHue F σ)
    (v : FinPlace F) (over : v.restrict (algebraMap ℚ F) = rat p) (ht : 0 ≤ t) :
    A.Guard {seam i j e, (Spot.cell (p:=p) F v).stepper (tack K j) t}
      ((Spot.cell (p:=p) F (σ • v)).stepper (tack K i) (b + exp (-l)*t)) := by
  rw [Spot.stepper_apply, Spot.tick_apply, Spot.stepper_apply, Spot.tick_apply,
    Spot.pin_cell F _ over, Spot.pin_cell F _ ((v.restrict_smul _).trans over),
    ← logp p, ← over, FinPlace.p_restrict]
  exact hv.stud ne he hue v ht

lemma cell_flip (hv : A.Vibrato) (ne : i ≠ j) (he : e.Sash l h b)
    {F : GField} {σ : F.G} (hue : e.MonoHue F σ)
    (v : FinPlace F) (over : v.restrict (algebraMap ℚ F) = rat p) (ht : 0 ≤ t) :
    A.Guard {seam i j e, (Spot.cell (p:=p) F v).stepper (tack K i) t}
      ((Spot.cell (p:=p) F (σ⁻¹ • v)).stepper (tack K j) (exp h * (b+t))) := by
  rw [Spot.stepper_apply, Spot.tick_apply, Spot.stepper_apply, Spot.tick_apply,
    Spot.pin_cell F _ over, Spot.pin_cell F _ ((v.restrict_smul _).trans over),
    ← logp p, ← over, FinPlace.p_restrict]
  exact hv.stud_flip ne he hue v ht

lemma timer (hv : A.Vibrato) (ne : i ≠ j) (he : e.Sash l h b) (ht : 0 ≤ t) :
    A.Guard {seam i j e, Local.timer p (tack K j) t}
      (Local.timer p (tack K i) (b + exp (-l)*t)) := by
  simpa only [timer_apply, Spot.tick_apply, Spot.pin_top, logp] using hv.base ne he (rat p) ht

lemma timer_flip (hv : A.Vibrato) (ne : i ≠ j) (he : e.Sash l h b) (ht : 0 ≤ t) :
    A.Guard {seam i j e, Local.timer p (tack K i) t}
      (Local.timer p (tack K j) (exp h * (b+t))) := by
  simpa only [timer_apply, Spot.tick_apply, Spot.pin_top, logp] using hv.base_flip ne he (rat p) ht

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Vibrato
