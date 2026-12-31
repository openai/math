module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Splitting a tight integral bound
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A function has enough integrable minorants to justify the bound. -/
def Credit (μ : Measure Ω) (r : ℝ) (f : Ω → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ g : Ω → ℝ, Integrable g μ ∧ g ≤ᵐ[μ] f ∧ a ≤ r * (∫ z, g z ∂μ) + ε

namespace Credit

variable {μ : Measure Ω} {r a b : ℝ} {f g : Ω → ℝ}

theorem le (h : Credit μ r f a) (hr : 0 < r)
    (ig : Integrable g μ) (hfg : f ≤ᵐ[μ] g) : a ≤ r * ∫ z, g z ∂μ := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨k, ik, hk, ha⟩ := h ε he
  exact ha.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (integral_mono_ae ik ig (hk.trans hfg)) hr.le) _)

theorem attain (h : Credit μ r f a) (hr : 0 < r)
    (ig : Integrable g μ) (hfg : f ≤ᵐ[μ] g) :
    ∃ k : Ω → ℝ, Integrable k μ ∧ k ≤ᵐ[μ] f ∧ a ≤ r * ∫ z, k z ∂μ := by
  choose u iu hu au using fun n : ℕ => h (1/(n+1:ℝ)) (by positivity)
  let k z := ⨆ n, u n z
  have he : ∀ᵐ z ∂μ, ∀ n, u n z ≤ f z := ae_all_iff.mpr hu
  have hk : k ≤ᵐ[μ] f := he.mono fun _ hz => ciSup_le hz
  have hul (n) : u n ≤ᵐ[μ] k := by
    filter_upwards [he] with z hz
    exact le_ciSup (f := fun m => u m z) ⟨f z, by rintro _ ⟨m,rfl⟩; exact hz m⟩ n
  have ik : Integrable k μ := integrable_of_le_of_le
    (AEMeasurable.iSup (fun n => (iu n).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    (hul 0) (hk.trans hfg) (iu 0) ig
  refine ⟨k, ik, hk, le_of_forall_pos_le_add fun ε he => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  exact (au n).trans (add_le_add (mul_le_mul_of_nonneg_left
    (integral_mono_ae (iu n) ik (hul n)) hr.le) hn.le)

/-- Tight bounds split, yielding integrability on each side. -/
theorem split (hf : Credit μ r f a) (hg : Credit μ r g b) (hr : 0 < r)
    (nf : ∀ z, 0 ≤ f z) (ng : ∀ z, 0 ≤ g z)
    (ih : Integrable (f + g) μ) (eh : a+b = r * ∫ z, (f + g) z ∂μ) :
    (Integrable f μ ∧ a = r * ∫ z, f z ∂μ) ∧
    (Integrable g μ ∧ b = r * ∫ z, g z ∂μ) := by
  obtain ⟨u, iu, hu, au⟩ := hf.attain hr ih (Eventually.of_forall fun z =>
    le_add_of_nonneg_right (ng z))
  obtain ⟨v, iv, hv, av⟩ := hg.attain hr ih (Eventually.of_forall fun z =>
    le_add_of_nonneg_left (nf z))
  have hle : u + v ≤ᵐ[μ] f + g := (hu.and hv).mono fun _ hz => add_le_add hz.1 hz.2
  have eq : (∫ z, (f + g) z ∂μ) = ∫ z, (u + v) z ∂μ := by
    refine le_antisymm (le_of_mul_le_mul_left ?_ hr) (integral_mono_ae (iu.add iv) ih hle)
    rw [← eh, integral_add' iu iv, mul_add]
    exact add_le_add au av
  have ez : f + g - (u + v) =ᵐ[μ] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae (hle.mono (fun _ h => sub_nonneg.mpr h))
      (ih.sub (iu.add iv))).mp ?_
    rw [integral_sub ih (iu.add iv), eq, sub_self]
  have eu : u =ᵐ[μ] f := by
    filter_upwards [hu,hv,ez] with z huz hvz e
    change f z + g z - (u z + v z) = 0 at e
    linarith only [huz,hvz,e]
  have ev : v =ᵐ[μ] g := by
    filter_upwards [eu,ez] with z h e
    change f z + g z - (u z + v z) = 0 at e
    linarith only [h,e]
  rw [eq, integral_add' iu iv, mul_add] at eh
  rw [← integral_congr_ae eu, ← integral_congr_ae ev]
  exact ⟨⟨iu.congr eu, by linarith only [au,av,eh]⟩, ⟨iv.congr ev, by linarith only [au,av,eh]⟩⟩

end Credit
end OAI.NumberTheory.Langlands.FundamentalCurve
