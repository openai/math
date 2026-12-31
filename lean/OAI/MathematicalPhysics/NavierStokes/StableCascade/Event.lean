module

public import OAI.Analysis.VectorCalculus.Definition

/-!
# The common envelope and singularity conclusions

Definitions used in Papers IV and V. We use a single constant `C` for all parts of
the localization bound (Paper IV `eq:first`).
-/

open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section

namespace StableCascade

open Set

/-- A singularity event records a time and a position. -/
abbrev Event := ℝ × R3

/-- Unbounded speed in every backward spacetime neighborhood. -/
def SingularSite (T : ℝ) (z : R3) (u : ℝ → R3 → R3) : Prop :=
  ∀ r > (0 : ℝ), ∀ B : ℝ, ∃ t ∈ Ioo 0 T, T - t < r ∧ ∃ x, ‖x - z‖ < r ∧ B < ‖u t x‖

/-- Uniform localization (envelope inequalities). -/
structure Envelope (C T : ℝ) (z : R3) (u : ℝ → R3 → R3) : Prop where
  pos : 0 < C
  lower : C⁻¹ ≤ T
  upper : T ≤ C
  loc : ‖z‖ ≤ C
  speed : ∀ t ∈ Ioo 0 T, ∀ x, ‖u t x‖ ≤ C * (1 + 1 / (Real.sqrt (T - t) + ‖x - z‖))

variable {C T : ℝ} {z : R3} {u v : ℝ → R3 → R3}

theorem Envelope.time_pos (h : Envelope C T z u) : 0 < T :=
  (inv_pos.mpr h.pos).trans_le h.lower

theorem SingularSite.congr (h : SingularSite T z u)
    (huv : EqOn u v (Ioo 0 T)) : SingularSite T z v := by
  intro r hr B
  obtain ⟨t, ht, h'⟩ := h r hr B
  exact ⟨t, ht, by rwa [← huv ht]⟩

theorem Envelope.congr (h : Envelope C T z u)
    (huv : EqOn u v (Ioo 0 T)) : Envelope C T z v :=
  { h with speed := fun t ht => huv ht ▸ h.speed t ht }

theorem Envelope.mono {C' : ℝ} (h : Envelope C T z u) (hC : C ≤ C') :
    Envelope C' T z u where
  pos := h.pos.trans_le hC
  lower := (inv_anti₀ h.pos hC).trans h.lower
  upper := h.upper.trans hC
  loc := h.loc.trans hC
  speed t ht x := (h.speed t ht x).trans (mul_le_mul_of_nonneg_right hC (by positivity))

/-- Inverting the envelope at a peak of height at least C(1+1/r). -/
theorem Envelope.locate (hC : 0 < C) {r} (hr : 0 < r) {t} (ht : t < T)
    {x} (cmp : C * (1 + 1 / r) ≤ C * (1 + 1 / (Real.sqrt (T - t) + ‖x - z‖))) :
    Real.sqrt (T - t) ≤ r ∧ ‖x - z‖ ≤ r := by
  have ht := Real.sqrt_pos.mpr (sub_pos.mpr ht)
  rw [mul_le_mul_iff_right₀ hC, add_le_add_iff_left,
    one_div_le_one_div hr (by positivity)] at cmp
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans cmp, (le_add_of_nonneg_left ht.le).trans cmp⟩

theorem SingularSite.eq_of_speed {z'} (hz : SingularSite T z' u)
    (hC : 0 < C) {S : ℝ} (hS : S < T)
    (speed : ∀ t ∈ Ioo S T, ∀ x, ‖u t x‖ ≤ C * (1 + 1 / (Real.sqrt (T - t) + ‖x - z‖))) :
    z' = z := by
  by_contra ne
  let r := ‖z' - z‖ / 2
  have hr : 0 < r := half_pos (norm_sub_pos_iff.mpr ne)
  obtain ⟨t, ht, dt, x, hx, hB⟩ := hz _ (lt_min hr (sub_pos.mpr hS)) (C * (1 + 1 / r))
  have ts := sub_lt_sub_iff_left _ |>.mp (lt_min_iff.mp dt).2
  have dx := (Envelope.locate hC hr ht.2 (hB.le.trans (speed t ⟨ts, ht.2⟩ x))).2
  rw [norm_sub_rev] at hx
  exact (norm_sub_le_norm_sub_add_norm_sub z' x z).not_gt
    ((add_lt_add_of_lt_of_le (lt_min_iff.mp hx).1 dx).trans_eq (add_halves _))

theorem Envelope.eq_of_singular (h : Envelope C T z u)
    {z'} (hz : SingularSite T z' u) : z' = z :=
  hz.eq_of_speed h.pos h.time_pos h.speed

theorem Envelope.unique_site (h : Envelope C T z u)
    (unbounded : ∀ B, ∃ t ∈ Ioo 0 T, ∃ x, B < ‖u t x‖)
    (z') : SingularSite T z' u ↔ z' = z := by
  refine ⟨h.eq_of_singular, ?_⟩
  rintro rfl ε hε B
  obtain ⟨r, hr, lt⟩ := exists_between (lt_min hε (Real.sqrt_pos.mpr hε))
  obtain ⟨t, ht, x, hB⟩ := unbounded (max (C * (1 + 1 / r)) B)
  obtain ⟨gap, loc⟩ := Envelope.locate h.pos hr ht.2 (((le_max_left ..).trans hB.le).trans (h.speed t ht x))
  refine ⟨t, ht, lt_of_not_ge fun ge => ?_, x, loc.trans_lt (lt.trans_le (min_le_left ..)),
    (le_max_right ..).trans_lt hB⟩
  exact lt.not_ge ((min_le_right ..).trans ((Real.sqrt_le_sqrt ge).trans gap))

/-! ### Transport across starts and viscosity change -/

namespace Envelope

variable {τ : ℝ}

/-- Prepend a short evolution. We include a weight to cover rough initial data
in the critical-space variant. -/
theorem prepend_weighted (hτ : 0 ≤ τ)
    (h : Envelope C T z (fun t => u (τ + t)))
    {D} (hD : τ + C ≤ D) (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t)
    (early : ∀ t ∈ Ioc 0 τ, ∀ x, ‖u t x‖ ≤ D * (1 + w t)) :
    τ + T ∈ Icc D⁻¹ D ∧ ‖z‖ ≤ D ∧
    ∀ t ∈ Ioo 0 (τ + T), ∀ x, ‖u t x‖ ≤ D *
      (1 + 1 / (Real.sqrt (τ + T - t) + ‖x - z‖) + w t) := by
  have le : C ≤ D := le_trans (le_add_of_nonneg_left hτ) hD
  have h' := h.mono le
  refine ⟨⟨h'.lower.trans (le_add_of_nonneg_left hτ), (add_le_add le_rfl h.upper).trans hD⟩,
    h'.loc, ?_⟩
  intro t ht x
  rcases le_or_gt t τ with short | long
  · exact (early t ⟨ht.1, short⟩ x).trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl) h'.pos.le)
  have speed := h'.speed (t - τ) ⟨sub_pos.mpr long, by linarith only [ht.2]⟩ x
  rw [add_sub_cancel, show T - (t - τ) = τ + T - t by ring] at speed
  exact speed.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hw t)) h'.pos.le)

theorem prepend (hτ : 0 ≤ τ)
    (h : Envelope C T z (fun t => u (τ + t))) {D} (hD : τ + C ≤ D)
    (early : ∀ t ∈ Ioc 0 τ, ∀ x, ‖u t x‖ ≤ D) :
    Envelope D (τ + T) z u := by
  obtain ⟨⟨lo, hi⟩, loc, speed⟩ := h.prepend_weighted hτ hD (fun _ => 0)
    (fun _ => le_rfl) (by simpa only [add_zero, mul_one])
  exact ⟨(add_pos_of_nonneg_of_pos hτ h.pos).trans_le hD, lo, hi, loc,
    by simpa only [add_zero] using speed⟩

section
open scoped Real

noncomputable def ratio (r s : ℝ) := min 1 (min (√r) s)

/-- Cost of reading the old velocity at (r t, s x + b) and
multiplying it by r/s. -/
noncomputable def fee (C r s : ℝ) (b : R3) : ℝ :=
  max (C * r) <| max (C / r) <| max (s⁻¹ * (C + ‖b‖)) ((r / s) * C * (ratio r s)⁻¹)

variable {r s : ℝ}

private theorem ratio_pos (hr : 0 < r) (hs : 0 < s) : 0 < ratio r s := by
  unfold ratio
  positivity

theorem fee_pos (hc : 0 < C) (hr : 0 < r) (s : ℝ) (b : R3) : 0 < fee C r s b :=
  lt_max_of_lt_left (mul_pos hc hr)

theorem continuous_fee {X : Type*} [TopologicalSpace X]
    (C : ℝ) {r s : X → ℝ} {b : X → R3}
    (cr : Continuous r) (cs : Continuous s) (cb : Continuous b)
    (pr : ∀ x, 0 < r x) (ps : ∀ x, 0 < s x) :
    Continuous (fun x => fee C (r x) (s x) (b x)) := by
  have c : Continuous (fun x => ratio (r x) (s x)) := by unfold ratio; fun_prop
  unfold fee
  fun_prop (disch := intro x; first | exact (pr _).ne' | exact (ps _).ne' |
    exact (ratio_pos (pr _) (ps _)).ne')

private theorem stretch (hr : 0 < r) (hs : 0 < s) (b : R3) (t : ℝ) (x : R3) :
    ratio r s * (√(T / r - t) + ‖x - s⁻¹ • (z - b)‖) ≤
      √(T - r * t) + ‖s • x + b - z‖ := by
  have time : T - r * t = r * (T / r - t) := by rw [mul_sub, mul_div_cancel₀ _ hr.ne']
  have space : s • x + b - z = s • (x - s⁻¹ • (z - b)) := by
    rw [smul_sub, smul_inv_smul₀ hs.ne']
    abel
  rw [time, space, Real.sqrt_mul hr.le, norm_smul_of_nonneg hs.le, mul_add]
  gcongr
  · exact min_le_of_right_le (min_le_left ..)
  · exact min_le_of_right_le (min_le_right ..)

private theorem stretch_inv {m x y : ℝ} (h : m * x ≤ y) (hx : 0 < x) (hm : 0 < m) (hm' : m ≤ 1) :
    1 + 1 / y ≤ m⁻¹ * (1 + 1 / x) := by
  rw [mul_add, mul_one]
  apply add_le_add (one_le_inv_iff₀.mpr ⟨hm, hm'⟩)
  exact (one_div_le_one_div_of_le (mul_pos hm hx) h).trans_eq (by ring)

/-- Transport by a change of scale and units. -/
theorem resize (hr : 0 < r) (hs : 0 < s) (b : R3) (h : Envelope C T z u)
    {D : ℝ} (hd : fee C r s b ≤ D) :
    Envelope D (T / r) (s⁻¹ • (z - b)) (fun t x => (r / s) • u (r * t) (s • x + b)) := by
  simp only [fee, max_le_iff] at hd
  have ha := div_pos hr hs
  refine ⟨(mul_pos h.pos hr).trans_le hd.1, (inv_anti₀ (mul_pos h.pos hr) hd.1).trans ?_,
    (div_le_div_of_nonneg_right h.upper hr.le).trans hd.2.1, le_trans ?_ hd.2.2.1, ?_⟩
  · rw [mul_inv, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right h.lower hr.le
  · have hsi := (inv_pos.mpr hs).le
    rw [norm_smul_of_nonneg hsi]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_of_le h.loc le_rfl) hsi
  intro t ht x
  have old : r * t ∈ Ioo 0 T := ⟨mul_pos hr ht.1, (lt_div_iff₀' hr).mp ht.2⟩
  have gain := stretch_inv (stretch (T := T) (z := z) hr hs b t x)
    (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)) (norm_nonneg _))
    (ratio_pos hr hs) (min_le_left ..)
  rw [norm_smul_of_nonneg ha.le]
  apply (mul_le_mul_of_nonneg_left (h.speed _ old _) ha.le).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_left gain (mul_pos ha h.pos).le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd.2.2.2 (by positivity)

end

/-- Viscosity change by factor `r`. -/
theorem rescale (r : ℝ) (hr : 0 < r) (C : ℝ) (hc : 0 < C) :
    ∃ D > 0, ∀ T z u, Envelope C T z u →
      Envelope D (T / r) z (fun t => r • u (r * t)) := by
  refine ⟨_, fee_pos hc hr 1 0, fun T z u h => ?_⟩
  change Envelope _ _ _ (fun t x => r • u (r * t) x)
  simpa only [inv_one, one_smul, add_zero, sub_zero, div_one] using
    resize hr zero_lt_one 0 h le_rfl

end Envelope

theorem singularSite_prepend {T τ : ℝ} (hτ : 0 ≤ τ) (hT : 0 < T) (z) (u) :
    SingularSite (τ + T) z u ↔ SingularSite T z (fun t => u (τ + t)) := by
  constructor
  · intro h r hr B
    obtain ⟨t, ht, lt, x, hx, hv⟩ := h (min r T) (lt_min hr hT) B
    obtain ⟨lt, lt'⟩ := lt_min_iff.mp lt
    refine ⟨t - τ, ⟨by linarith only [lt'], by linarith only [ht.2]⟩, by linarith only [lt],
      x, (lt_min_iff.mp hx).1, ?_⟩
    simpa only [add_sub_cancel] using hv
  · intro h r hr B
    obtain ⟨t, ht, lt, hx⟩ := h r hr B
    exact ⟨τ + t, ⟨add_pos_of_nonneg_of_pos hτ ht.1, by gcongr; exact ht.2⟩,
      by linarith only [lt], hx⟩

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
