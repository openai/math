module

public import OAI.NumberTheory.Langlands.BlochKato.Shade.Interaction
public import OAI.NumberTheory.Langlands.BlochKato.Cal.SolarMid
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.BlochKato.Cal.SolarMidCAT
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Eye implications, pointwise

Interaction and metric laws in `Eye` terms. Statements are pointwise,
for arbitrary states and arbitrary tones and at each phase.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Eye

open MeasureTheory EN Lab

variable {Ω : Type} {X : Geo finiteKit} [IsCone X]

@[simp] theorem shade_ofShade (d : Ω → Shade X) :
    (ofShade d).shade = d := by
  funext ω
  ext A x y
  simp only [ofShade, shade, one_dilate]

theorem prismatic_ofShade (d : Ω → Shade X) (hp : ∀ ω, (d ω).Prismatic) :
    (ofShade d).Prismatic := by
  unfold Prismatic
  rwa [shade_ofShade]

namespace Law

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem ofShade {d : Ω → Shade X} (hl : ∀ ω, (d ω).Law)
    (hm : ∀ ⦃A⦄ (x y : State X A), AEMeasurable (fun ω => (d ω).D x y) μ) :
    (Eye.ofShade d).Law μ where
  law := by rwa [shade_ofShade]
  meas_D := by intro A x y; rw [shade_ofShade]; apply hm
  δ_eq := by intro A x y s ω; rw [shade_ofShade]; rfl
  J_eq := by intro A x t ω; rw [shade_ofShade]; rfl

variable {A B : Lab finiteKit} {e : Eye X Ω} (h : e.Law μ)
include h

theorem J_mixed (x y : State X A) (t u : Tone A) (ω) :
    |(e.J x t ω - e.J x u ω) - (e.J y t ω - e.J y u ω)| ≤
      dist x y * dist (t.state X) (u.state X) := by
  simp only [h.J_eq]
  exact ((h.law ω).j_mixed ..).trans
    (mul_le_mul_of_nonneg_left ((h.law ω).le ..) dist_nonneg)

theorem J_zero_left (t : Tone A) (ω) : e.J 0 t ω = 0 := by
  rw [h.J_eq, (h.law ω).j_zero_left]

theorem J_zero_right (x : State X A) (ω) : e.J x 0 ω = 0 := by
  rw [h.J_eq, Tone.state_zero, (h.law ω).j_zero_right]

theorem J_lip (x y : State X A) (t : Tone A) (ω) :
    |e.J x t ω - e.J y t ω| ≤ dist x y * dist (t.state X) 0 := by
  simpa only [h.J_zero_right, Tone.state_zero, sub_zero] using h.J_mixed x y t 0 ω


theorem J_pull (g : Gate A B) (x : State X A) {t : Tone B} (ht : t.Good) (ω) :
    e.J x (Tone.pull g t) ω = e.J (push g x) t ω := by
  rw [h.J_eq, h.J_eq, Tone.state_pull _ _ ht, ← (h.law ω).j_gate g, push_push_symm]

theorem J_warm (x : State X A) (t : Tone A) (a : ℝ) (ω) :
    e.J (warm x a) t ω = e.J x t ω + a * lon (t.state X) := by
  rw [h.J_eq, h.J_eq, (h.law ω).j_warm_left]

theorem J_shift (x : State X A) {t : Tone A} (ht : t.Good) (a : ℝ) (ω) :
    e.J x (t.shift a) ω = e.J x t ω + a * lon x := by
  rw [h.J_eq, h.J_eq, Tone.state_shift _ ht, (h.law ω).j_warm]

theorem J_full (x : State X A) (a : ℝ) (ω) :
    e.J x (Tone.full A a) ω = a * lon x := by
  rw [h.J_eq, Tone.state_full, anchor, (h.law ω).j_warm,
    (h.law ω).j_zero_right, zero_add]

/-- Thermal interaction on a product, one side a full thermal translation. -/
theorem J_prism (p : e.Prismatic) (x : State X A) (y : State X B) {t : Tone A}
    (ht : t.Good) (a : ℝ) (ω) :
    e.J (x ⊗ₑ y) (t.product (Tone.full B a)) ω = e.J x t ω + a * lon y := by
  rw [h.J_eq, h.J_eq, Tone.state_product _ ht (Tone.good_full ..),
    Tone.state_full, (h.law ω).j_prism (p ω)]

variable {s : ℝ}

omit [IsCone X] in
theorem δ_nonneg (x y : State X A) (s : ℝ) (ω) : 0 ≤ e.δ x y s ω := by
  rw [h.δ_eq]; apply (h.law ω).nonneg

omit [IsCone X] in
theorem δ_symm (x y : State X A) (s : ℝ) (ω) : e.δ x y s ω = e.δ y x s ω := by
  rw [h.δ_eq, h.δ_eq]; apply (h.law ω).symm

omit [IsCone X] in
theorem δ_triangle (x y z : State X A) (s : ℝ) (ω) :
    e.δ x z s ω ≤ e.δ x y s ω + e.δ y z s ω := by
  simp only [h.δ_eq]; apply (h.law ω).triangle

theorem δ_le (x y : State X A) (hs : 0 ≤ s) (ω) :
    e.δ x y s ω ≤ s * dist x y := by
  rw [h.δ_eq, ← dist_dilate _ _ hs]; apply (h.law ω).le

theorem δ_norm (x : State X A) (hs : 0 ≤ s) (ω) :
    e.δ x 0 s ω = s * dist x 0 := by
  rw [h.δ_eq, dilate_zero, (h.law ω).norm, dist_dilate_zero _ hs]

theorem δ_gate (g : Gate A B) (x y : State X A) (s : ℝ) (ω) :
    e.δ (push g x) (push g y) s ω = e.δ x y s ω := by
  rw [h.δ_eq, h.δ_eq, ← push_dilate, ← push_dilate, (h.law ω).gate]

theorem δ_prism (p : e.Prismatic) (x y : State X A) (z : State X B) (s : ℝ) (ω) :
    e.δ (x ⊗ₑ z) (y ⊗ₑ z) s ω = e.δ x y s ω := by
  rw [h.δ_eq, h.δ_eq, dilate_tens, dilate_tens, (h.law ω).prism (p ω)]

theorem δ_prism' (p : e.Prismatic) (x : State X A) (y z : State X B) (s : ℝ) (ω) :
    e.δ (x ⊗ₑ y) (x ⊗ₑ z) s ω = e.δ y z s ω := by
  rw [h.δ_eq, h.δ_eq, dilate_tens, dilate_tens, (h.law ω).prism' (p ω)]

theorem δ_prism_le (p : e.Prismatic) (x y : State X A) (z w : State X B) (s : ℝ) (ω) :
    e.δ x y s ω ≤ e.δ (x ⊗ₑ z) (y ⊗ₑ w) s ω := by
  rw [h.δ_eq, h.δ_eq, dilate_tens, dilate_tens]
  apply (h.law ω).prism_le (p ω)

theorem δ_warm_sq (x y : State X A) (a : ℝ) (hs : 0 ≤ s) (ω) :
    e.δ (warm x a) y s ω ^ 2 =
      e.δ x y s ω ^ 2 + s^2 * (2*a*(lon x - lon y) + a^2 * X.rate A) := by
  rw [h.δ_eq, h.δ_eq, dilate_warm _ _ hs, (h.law ω).D_warm_sq,
    lon_dilate _ hs, lon_dilate _ hs]
  ring

/-! ## Solar midpoint certificates -/

omit [IsCone X] in
theorem solarQuad (x y p z : State X A) (s : ℝ) (ω) :
    Cal.SolarQuad (e.δ x y s ω ^ 2) (e.δ x p s ω ^ 2) (e.δ y p s ω ^ 2)
      (e.δ x z s ω ^ 2) (e.δ y z s ω ^ 2) (e.δ p z s ω ^ 2) := by
  obtain ⟨F⟩ := (h.law ω).exists_image A
  simp only [h.δ_eq, ← F.dist_pt]; apply Cal.solarQuad_cat

private theorem trap {ω} (F : (e.shade ω).Image A) (x : State X A) (t : Tone A) (hs : 0 < s) :
    Cal.SolarTrap (F.pt 0) (F.pt (t.state X)) s 0 (e.J x t ω) (F.pt (dilate s x)) := by
  unfold Cal.SolarTrap
  rw [dist_comm (F.pt 0)]
  simp only [h.J_eq, sub_zero, F.dist_pt, (h.law ω).norm, dist_dilate_zero _ hs.le]
  exact (h.law ω).trap x _ hs

theorem solarLip (x y : State X A) (t : Tone A) (hs : 0 < s) (ω) :
    Cal.SolarLip s (dist (t.state X) 0 ^ 2) (e.J x t ω) (e.J y t ω) (e.δ x y s ω ^ 2) := by
  obtain ⟨F⟩ := (h.law ω).exists_image A
  have a := Cal.solarLip_cat (h.trap F x t hs) (h.trap F y t hs)
  rw [dist_comm, F.dist_pt, (h.law ω).norm, F.dist_pt] at a
  rwa [h.δ_eq]

theorem solarMid (x y p : State X A) (t : Tone A) (hs : 0 < s) (ω) :
    Cal.SolarMid s (dist (t.state X) 0 ^ 2) (e.J x t ω) (e.J y t ω) (e.J p t ω)
      (e.δ x y s ω ^ 2) (e.δ x p s ω ^ 2) (e.δ y p s ω ^ 2)
      (e.δ x y (2*s) ω ^ 2) := by
  obtain ⟨F⟩ := (h.law ω).exists_image A
  have m (z : State X A) :
      F.pt (dilate s z) = interp (F.pt 0) (F.pt (dilate (2*s) z)) (1/2) := by
    have n (v : State X A) : (e.shade ω).D 0 v = dist 0 v := by
      rw [(h.law ω).symm, (h.law ω).norm, dist_comm]
    rw [← (h.law ω).pt_interp F (n _) (by norm_num) (by norm_num),
      interp_zero_left _ (by norm_num) (by norm_num),
      dilate_dilate _ (by norm_num) (by positivity), show 1/2 * (2*s) = s by ring]
  have a := Cal.solarMid_cat (h.trap F x t hs) (h.trap F y t hs)
    (h.trap F p t hs) (m x) (m y)
  rw [dist_comm] at a
  simp only [h.δ_eq]
  simpa only [F.dist_pt, (h.law ω).norm] using a

end Law
end OAI.NumberTheory.Langlands.BlochKato.Eye
