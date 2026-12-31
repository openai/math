module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
public import OAI.NumberTheory.Langlands.PlacesAction
public import OAI.NumberTheory.Langlands.PrimeDefs

/-!
# Sharp unary guard for a short seam

Expose the exact estimate in charge units (duration/log p). `base`
is the unconditional estimate; `stud` its localization through the
color, using a finite-level field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {R : Type} [Ring R]

structure Vibrato (A : Fabric R (Paint K)) : Prop where
  base {i j : ℕ} (ne : i ≠ j) {e : Seam K} {l h b} (he : e.Sash l h b)
    (v : FinPlace ℚ) {t : ℝ} (ht : 0 ≤ t) :
      A.Guard {seam i j e, tack K j ((t * logPrime v.p) • Pin.base v.toPlace)}
        (tack K i (((b + exp (-l)*t) * logPrime v.p) • Pin.base v.toPlace))
  stud {i j : ℕ} (ne : i ≠ j) {e : Seam K} {l h b} (he : e.Sash l h b)
    {F : GField} {σ : F.G} (hue : e.MonoHue F σ) (v : FinPlace F) {t : ℝ} (ht : 0 ≤ t) :
      A.Guard {seam i j e, tack K j ((t * logPrime v.p) • Pin.stud F v.toPlace)}
        (tack K i (((b + exp (-l)*t) * logPrime v.p) • Pin.stud F (σ • v).toPlace))

namespace Vibrato

variable {A : Fabric R (Paint K)} {i j : ℕ} {e : Seam K} {l h b t : ℝ}

lemma base_flip (hv : A.Vibrato) (ne : i ≠ j) (he : e.Sash l h b)
    (v : FinPlace ℚ) (ht : 0 ≤ t) :
    A.Guard {seam i j e, tack K i ((t * logPrime v.p) • Pin.base v.toPlace)}
      (tack K j ((exp h * (b+t) * logPrime v.p) • Pin.base v.toPlace)) := by
  rw [← e.seam_flip, mul_add]
  simpa only [neg_neg] using hv.base ne.symm he.flip v ht

lemma stud_flip (hv : A.Vibrato) (ne : i ≠ j) (he : e.Sash l h b)
    {F : GField} {σ : F.G} (hue : e.MonoHue F σ)
    (v : FinPlace F) (ht : 0 ≤ t) :
    A.Guard {seam i j e, tack K i ((t * logPrime v.p) • Pin.stud F v.toPlace)}
      (tack K j ((exp h * (b+t) * logPrime v.p) • Pin.stud F (σ⁻¹ • v).toPlace)) := by
  rw [← e.seam_flip, mul_add]
  simpa only [neg_neg] using hv.stud ne.symm he.flip hue.flip v ht

end Vibrato
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
