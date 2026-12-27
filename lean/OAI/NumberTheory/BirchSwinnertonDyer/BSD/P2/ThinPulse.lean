module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TapeThin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.Cell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Lsc

/-!
# Single-colour pulses

We take the open-band version for lower semicontinuity. The corresponding prior
pole is half-open, but the kernel is unchanged.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology MeasureTheory
open scoped Classical

namespace BSD.P2

namespace FreqBox

variable (B : FreqBox) (F : Level) (g : F.G)

noncomputable def pulse : Profile :=
  B.h • (⟨F, g, B.x, B.y, B.xy⟩ : TimeCell).openProfile

lemma lsc_pulse : (B.pulse F g).Lsc :=
  Profile.Lsc.smul
    ⟨⟨TimeCell.openProfile_nonneg _, TimeCell.compact_openProfile _⟩,
      TimeCell.lowerSemicontinuous_openProfile _⟩ B.pos.le

lemma pulse_nonneg : 0 ≤ B.pulse F g := (B.lsc_pulse F g).nonneg

lemma bv_pulse : (B.pulse F g).BV := (TimeCell.bv_openProfile _).smul _

lemma atLevel_pulse : (B.pulse F g).AtLevel F := (TimeCell.atLevel_openProfile _).smul _

lemma mu_pulse : (B.pulse F g).mu = B.μ / F.degree := by
  rw [pulse, Profile.mu_smul, TimeCell.mu_openProfile]
  exact (mul_div_assoc _ _ _).symm

lemma nu_pulse : (B.pulse F g).nu = B.ν / F.degree := by
  rw [pulse, Profile.nu_smul, TimeCell.nu_openProfile]
  exact (mul_div_assoc _ _ _).symm

lemma pulse_apply (z) : B.pulse F g z =
    if z.t ∈ Ioo B.x B.y ∧ F.res z.g = g then B.h else 0 := by
  rw [pulse, Profile.smul_apply, TimeCell.openProfile_apply, TimeCell.interior_set]
  simp [TimeCell.band, Set.indicator]

lemma mu_pulse_pos : 0 < (B.pulse F g).mu := by
  rw [mu_pulse]
  exact div_pos B.μ_pos (Nat.cast_pos.mpr F.degree_pos)

lemma nu_pulse_pos : 0 < (B.pulse F g).nu := by
  rw [nu_pulse]
  exact div_pos B.ν_pos (Nat.cast_pos.mpr F.degree_pos)

lemma pulse_ne_iff (z) : B.pulse F g z ≠ 0 ↔ z.t ∈ Ioo B.x B.y ∧ F.res z.g = g := by
  rw [pulse_apply]
  split_ifs <;> simp_all [B.pos.ne']

lemma pulse_le_h (z) : B.pulse F g z ≤ B.h := by
  rw [pulse_apply]
  split_ifs
  · exact le_rfl
  · exact B.pos.le

lemma right_pulse (z : TimeAxis) :
    (B.pulse F g).right z = (B.trans z.t).pulse F (g * F.res z.g) := by
  ext y
  rw [Profile.right_apply, pulse_apply, pulse_apply]
  apply if_congr _ rfl rfl
  simp [← sub_eq_add_neg, lt_sub_iff_add_lt, sub_lt_iff_lt_add, mul_inv_eq_iff_eq_mul]

lemma left_pulse (z : TimeAxis) :
    (B.pulse F g).left z = (B.trans z.t).pulse F (F.res z.g * g) := by
  ext y
  rw [Profile.left_apply, pulse_apply, pulse_apply]
  apply if_congr _ rfl rfl
  rw [TimeType.mul_t, TimeType.inv_t, ← sub_eq_neg_add]
  simp [lt_sub_iff_add_lt, sub_lt_iff_lt_add, inv_mul_eq_iff_eq_mul]

lemma strictlyInside_pulse {B C : FreqBox} (hx : C.x < B.x) (hy : B.y < C.y) (hh : B.h < C.h) :
    (B.pulse F g).StrictlyInside (C.pulse F g) := by
  refine ⟨C.h - B.h, sub_pos.mpr hh, ?_⟩
  have ht : Tendsto TimeType.t (𝓝 (1 : TimeAxis)) (𝓝 0) :=
    TimeType.continuous_t.continuousAt
  have hc : Tendsto (fun u : TimeAxis => F.res u.g) (𝓝 1) (𝓝 1) := by
    simpa only [ContinuousAt, Function.comp_apply, map_one] using!
      (TimeType.continuous_g.comp F.continuous_resTime).continuousAt (x := 1)
  have he : ∀ᶠ u : TimeAxis in 𝓝 1, F.res u.g = 1 := by simpa using hc
  filter_upwards [ht.eventually (Ioo_mem_nhds (sub_neg.mpr hx) (sub_pos.mpr hy)),
    he] with u ht' he'
  intro z hz
  rcases (B.pulse_ne_iff F g z).mp hz.ne' with ⟨⟨l,r⟩,c⟩
  have ha : (z * u).t ∈ Ioo C.x C.y ∧ F.res (z * u).g = g := by
    rw [TimeType.mul_t, TimeType.mul_g, map_mul, he', c, mul_one]
    exact ⟨⟨by linarith, by linarith⟩, rfl⟩
  rw [C.pulse_apply, _root_.ite_eq_left ha]
  linarith only [B.pulse_le_h F g z]

end FreqBox

namespace ThinBox

variable {x : ℝ} {B : ℕ → FreqBox}

lemma within_pulse {z : TimeAxis} (h : ThinBox z.t B) (F : Level)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ((B n).pulse F (F.res z.g)).Within F z δ := by
  filter_upwards [h.tendsto_h.eventually (gt_mem_nhds hδ),
    h.tendsto_x.eventually (lt_mem_nhds (sub_lt_self z.t hδ)),
    h.tendsto_y.eventually (gt_mem_nhds (lt_add_of_pos_right z.t hδ))]
    with n hh hx hy
  refine ⟨fun a => ((B n).pulse_le_h F _ a).trans hh.le, ?_, ?_⟩
  · intro a ha
    obtain ⟨⟨ha1,ha2⟩,_⟩ := ((B n).pulse_ne_iff F _ _).mp ha
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact fun a ha => (((B n).pulse_ne_iff F _ a).mp ha).2

lemma tendsto_mu_pulse (h : ThinBox x B) (F : Level) (g : F.G) :
    Tendsto (fun n => ((B n).pulse F g).mu) atTop (𝓝 0) := by
  simpa only [FreqBox.mu_pulse, zero_div] using h.tendsto_μ.div_const (F.degree : ℝ)

lemma tendsto_nu_pulse (h : ThinBox x B) (F : Level) (g : F.G) :
    Tendsto (fun n => ((B n).pulse F g).nu) atTop (𝓝 0) := by
  simpa only [FreqBox.nu_pulse, zero_div] using h.tendsto_ν.div_const (F.degree : ℝ)

lemma tendsto_nu_div_mu_pulse (h : ThinBox x B) (F : Level) (g : F.G) :
    Tendsto (fun n => ((B n).pulse F g).nu / ((B n).pulse F g).mu) atTop (𝓝 (Real.exp x)) := by
  have hF := (Nat.cast_pos (α := ℝ).mpr F.degree_pos).ne'
  simpa only [FreqBox.nu_pulse, FreqBox.mu_pulse, div_div_div_cancel_right₀ hF] using
    h.tendsto_ν_div_μ

end ThinBox

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
