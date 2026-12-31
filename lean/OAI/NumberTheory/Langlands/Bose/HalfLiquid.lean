module

public import OAI.NumberTheory.Langlands.Bose.Energy
public import OAI.NumberTheory.Langlands.Bose.Squeeze

/-!
# Half-space integrals
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace OAI.NumberTheory.Langlands.Bose

namespace AxialDensity

variable (d : AxialDensity)

def Even : Prop := ∀ x z, d.val (pt (-x) z) = d.val (pt x z)

lemma ae_fst_ne_zero : ∀ᵐ x ∂d.bulk, x.fst ≠ 0 := by
  have hm : MeasurePreserving WithLp.ofLp (volume : Measure Space)
      (volume.prod volume) := WithLp.volume_preserving_ofLp ℝ ℂ
  exact (withDensity_absolutelyContinuous _ _).ae_le (hm.quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst.ae
      (show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff])))

lemma flip (he : d.Even) :
    MeasurePreserving (fun x : Space => pt (-x.fst) x.snd) d.bulk d.bulk := by
  refine ⟨by unfold pt; fun_prop, ?_⟩
  have h : d.bulk.map (squeeze (-1)) = d.bulk.map (squeeze 1) := by
    have g := d.squeeze_eq (t := -1) (by norm_num)
    have f := d.squeeze_eq (t := 1) (by norm_num)
    norm_num at g f
    rw [g, f]
    unfold Even at he
    simp [scaled, dval, he]
  have hm : Measurable (WithLp.toLp 2 : ℝ × ℂ → Space) := by fun_prop
  apply_fun Measure.map (WithLp.toLp 2) at h
  rw [Measure.map_map hm (by fun_prop), Measure.map_map hm (by fun_prop)] at h
  have eq (t : ℝ) :
      (WithLp.toLp 2 ∘ squeeze t) = fun x => pt (t*x.fst) x.snd := rfl
  rw [eq, eq] at h
  simpa using h

variable {f g : ℂ → ℝ}

lemma integrable_step (hf : Integrable (fun x => f x.snd) d.bulk)
    (hg : Integrable (fun x => g x.snd) d.bulk) :
    Integrable (fun x => if x.fst ≤ 0 then f x.snd else g x.snd) d.bulk := by
  have hm : MeasurableSet {x : Space | x.fst ≤ 0} :=
    measurableSet_le (by fun_prop) measurable_const
  exact Integrable.piecewise (s := {x : Space | x.fst ≤ 0}) hm hf.integrableOn hg.integrableOn

lemma step (he : d.Even) (hf : Integrable (fun x => f x.snd) d.bulk)
    (hg : Integrable (fun x => g x.snd) d.bulk) :
    ∫ x, (if x.fst ≤ 0 then f x.snd else g x.snd) ∂d.bulk =
      ((∫ x, f x.snd ∂d.bulk) + (∫ x, g x.snd ∂d.bulk))/2 := by
  let s (x : Space) := if x.fst ≤ 0 then f x.snd else g x.snd
  let a (x : Space) := pt (-x.fst) x.snd
  have hs : Integrable s d.bulk := d.integrable_step hf hg
  have ha : MeasurePreserving a d.bulk d.bulk := d.flip he
  have eq : ∫ x, s (a x) ∂d.bulk = ∫ x, s x ∂d.bulk := by
    rw [← integral_map ha.measurable.aemeasurable, ha.map_eq]
    rw [ha.map_eq]
    exact hs.1
  suffices (∫ x, s x ∂d.bulk) + (∫ x, s (a x) ∂d.bulk) =
      (∫ x, f x.snd ∂d.bulk) + (∫ x, g x.snd ∂d.bulk) by
    rw [← this, eq, add_self_div_two]
  rw [← integral_add hf hg, ← integral_add hs]
  · apply integral_congr_ae
    filter_upwards [d.ae_fst_ne_zero] with x hx
    rcases lt_or_gt_of_ne hx with h|h
    · simp [s, a, h.le, h.not_ge]
    · simp [s, a, h.le, h.not_ge, add_comm]
  · have hs' : Integrable s (d.bulk.map a) := by rwa [ha.map_eq]
    exact hs'.comp_measurable ha.measurable

end AxialDensity

lemma even_liquidDensity : liquidDensity.Even := by
  intro x z
  change kernel3 _ = kernel3 _
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  simp

lemma half_liquid3 {f : ℂ → ℝ} (hf : Integrable (fun x => f x.snd) liquid3) :
    (∫ x, if x.fst ≤ 0 then f x.snd else 0 ∂liquid3) = amount f/2 := by
  simpa [amount] using
    liquidDensity.step even_liquidDensity hf (g := fun _ => 0) (integrable_zero ..)

end OAI.NumberTheory.Langlands.Bose
