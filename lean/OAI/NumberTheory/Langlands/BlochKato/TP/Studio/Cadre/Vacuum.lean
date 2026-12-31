module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.WindowLength
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Scalar
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.CadreFits

/-!
# Size of a scalar pilot window
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Cadre

open Filter
open scoped ENNReal

variable (D : Cadre K)

theorem vacuum {κ : ℕ → Cardinal.{0}} (T : Transfer (fun _ => D.E) κ) (hv : D.Vertical)
    (hz : ∀ (m : ℕ) [NeZero m], D.E.length (D.scalar m) = ENNReal.ofReal (Real.log m))
    {P : ∀ n, ℝ → Set (D.scalar (mg n))}
    (h : Gauge (fun _ => D.E) P) {X : Type} [AddCommGroup X] [Module T.target.R X]
    (W : Window (h.ball T) X) : T.target.length X = 1 := by
  have fit (n : ℕ) : Fits D.E (D.scalar (mg n)) (mg n) 1 :=
    D.fits_single 0 hv zero_le_one (by simpa only [one_mul] using hz)
  have cl := T.clean _ (Eventually.of_forall fun n => (fit n).clear)
  have sh := T.short _ (v := fun _ => 1) (by growth)
    (Eventually.of_forall fun n => (fit n).cost)
  have hp : 1 < 2 := by decide
  apply tendsto_nhds_unique (h.tendsto_length T cl sh hp W)
  have tt := weight_tendsto_of_approx (a := 1) (x := fun n => Real.log (level 2 n))
    (by growth [approx_log_level hp])
  rw [ENNReal.ofReal_one] at tt
  apply tt.congr'
  filter_upwards [level_dvd_mg hp] with n hn
  have : NeZero (level 2 n) := ⟨(level_pos hp n).ne'⟩
  exact congrArg (_ * ·) ((D.cost_single 0 hv _ hn).trans (hz _)).symm

lemma Oiled.gauge {D : Cadre K} {P : ∀ (m : ℕ) [NeZero m], ℝ → Set (D.scalar m)}
    (h : D.Oiled P) :
    Gauge (fun _ => D.E) (fun n => P (mg n)) := by
  obtain ⟨C, h⟩ := h
  exact ⟨C, fun _ => 1, by growth, Eventually.of_forall fun n => h _⟩

end Cadre

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
