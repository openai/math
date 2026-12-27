module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spoke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-! From windows to seams. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke

open P2

variable {w : Spoke} {F : Level}


lemma compact (w : Spoke) : w.profile.Compact := by
  by_cases h : w.Valid
  · exact h.compact
  · rw [profile, _root_.dite_eq_right h]
    exact ⟨0, fun z hz => (hz rfl).elim⟩

open scoped ContDiff in
lemma fibre_smooth (w : Spoke) (g) : ContDiff ℝ ∞ (fun t => w.profile ⟨t,g⟩) := by
  by_cases h : w.Valid
  · simpa only [h.apply] using (w g).smooth
  · rw [profile, _root_.dite_eq_right h]
    exact contDiff_const

lemma decay (w : Spoke) (a : ℝ) : w.profile.HasDecay a :=
  .of_compact w.compact w.fibre_smooth

lemma smooth (w : Spoke) : w.profile.Smooth :=
  ⟨1,by norm_num,w.decay 1⟩

def seam (w : Spoke) : Seam := ⟨w.profile, w.smooth⟩

@[simp] lemma seam_toProfile (w : Spoke) : w.seam.toProfile = w.profile := rfl

@[simp] lemma seam_nonneg (w : Spoke) : 0 ≤ w.seam := w.profile_nonneg

@[simp] lemma seam_zero : seam 0 = 0 := Seam.toProfile_injective profile_zero

lemma AtLevel.seam (h : w.AtLevel F) : w.seam.AtLevel F := h.profile

lemma seam_mem {z} (hz : w.seam z ≠ 0) : w.lo ≤ z.t ∧ z.t ≤ w.hi := by
  by_cases h : w.Valid
  · have ht : w.profile z ≠ 0 := hz
    rw [h.apply] at ht
    exact h.times_subset ⟨_, ((w _).nonneg _).lt_of_ne' ht⟩
  · simp [profile,h] at hz

lemma Valid.mono_mass {v} (h : w.Valid) (h' : Valid v) (e : w ≤ v) :
    w.mass ≤ v.mass := Profile.mu_mono ((h.profile_le h').mpr e)

lemma mass_const (x : P3.Stars.Window) : mass (fun _ => x) = ∫ t, x t := by
  simp only [mass, Profile.mu, (Valid.const x).apply]
  exact Profile.integral_comp_of_mp TimeType.measurePreserving_t
    x.smooth.continuous.aestronglyMeasurable

lemma Valid.mass_pos_iff (h : w.Valid) : 0 < w.mass ↔ w ≠ 0 := by
  constructor
  · rintro hm rfl
    simp at hm
  intro hw
  apply Profile.mu_pos
  · refine w.profile_nonneg.lt_of_ne' (fun h0 => ?_)
    rw [← profile_zero] at h0
    apply hw
    exact le_antisymm ((h.profile_le valid_zero).mp h0.le) (fun g => (w g).zero_le)
  · exact Profile.continuous_iff.mpr fun g => (w.fibre_smooth g).continuous

/-- Same up to vertical dilation; from `w` to `w'` by factor `z`. -/
structure Zoom (z : ℝ) (w w' : Spoke) : Prop where
  pos : 0 < z
  apply (g t) : w' g t = z * w g t

namespace Zoom

variable {z : ℝ} {w' : Spoke}

lemma symm (h : Zoom z w w') : Zoom z⁻¹ w' w :=
  ⟨inv_pos.mpr h.pos, fun g t => by rw [h.apply, inv_mul_cancel_left₀ h.pos.ne']⟩

lemma level (h : Zoom z w w') (hw : w.AtLevel F) : w'.AtLevel F := by
  intro g g' e
  ext t
  rw [h.apply, h.apply, hw e]

lemma valid (h : Zoom z w w') : w.Valid → w'.Valid :=
  Exists.imp fun _ => h.level

lemma times (h : Zoom z w w') : w'.times = w.times := by
  simp only [Spoke.times, h.apply, mul_pos_iff_of_pos_left h.pos]

lemma lo (h : Zoom z w w') : w'.lo = w.lo :=
  congrArg sInf h.times
lemma hi (h : Zoom z w w') : w'.hi = w.hi :=
  congrArg sSup h.times

lemma profile (h : Zoom z w w') : w'.profile = z • w.profile := by
  by_cases hw : w.Valid
  · ext
    simp [(h.valid hw).apply, hw.apply, h.apply]
  · simp [Spoke.profile, hw, mt h.symm.valid hw]

lemma mass (h : Zoom z w w') : w'.mass = z * w.mass := by
  rw [Spoke.mass, h.profile, Profile.mu_smul]; rfl

lemma seam (h : Zoom z w w') : w'.seam = z • w.seam :=
  Seam.toProfile_injective h.profile

end Zoom

/-- Root mass. -/
def nu (w : Spoke) : ℝ := w.profile.nu

lemma nu_nonneg (w : Spoke) : 0 ≤ w.nu :=
  Profile.nu_nonneg w.profile_nonneg

lemma Zoom.nu {z : ℝ} {w' : Spoke} (h : Zoom z w w') : w'.nu = z * w.nu := by
  rw [Spoke.nu, h.profile, Profile.nu_smul]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke
