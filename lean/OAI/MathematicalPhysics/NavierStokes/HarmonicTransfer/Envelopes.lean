module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Macro
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Envelopes

Envelope calculus and interpolation estimates after removing time or axial
modulation (Paper II A7).

* Geometry of the local radius. In contrast with the fixed cap, the axial
  interpolation radius grows (up to a cutoff) as we leave the core.
* Stability under operations (including derivatives); closedness.
* Local amplitude bounds promote to derivative bounds at the symbol rate.
  We only need such bounds on one direction at a time.
* Widening: the full axial condition is particularly important in the
  narrow class, including the upstream and earlier-era gains. Narrow
  symbols are also wide symbols provided the spatial support allows it.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open scoped FastPack
open Analysis.AsymptoticField

variable [Scale]

/-! ## Rate geometry -/

section

variable (w : Width) {z z' u : 𝓡}

namespace Zone

theorem bp : 1 < ‖B‖ := by tfast

theorem bp' : 0 < ‖B‖ := zero_lt_one.trans bp

theorem rp : 0 < ‖rho‖ := by tfast

theorem C_eq : ‖C‖ = ‖rho‖⁻¹ := by tfast

theorem rho_lt_K : ‖rho‖ < ‖K‖ := by tfast

end Zone
open Zone

namespace Width

@[simp] theorem tRate_narrow : narrow.tRate = ‖sig‖ := rfl
@[simp] theorem tRate_wide : wide.tRate = ‖Om‖ := rfl
@[simp] theorem zMax_narrow : narrow.zMax = ‖rho‖ := rfl
@[simp] theorem zMax_wide : wide.zMax = 1 := rfl

theorem inv_zMax_lt : w.zMax⁻¹ < ‖B‖ := by cases w <;> tfast

theorem tRate_pos : 0 < w.tRate := by cases w <;> tfast

theorem tRate_lt_one : w.tRate < 1 := by cases w <;> tfast

theorem tRate_le : w.tRate ≤ ‖Om‖ := by cases w <;> tfast

theorem rho_le_zMax : ‖rho‖ ≤ w.zMax := by cases w <;> tfast

theorem zMax_le : w.zMax ≤ 1 := by cases w <;> tfast

theorem zMax_pos : 0 < w.zMax := rp.trans_le w.rho_le_zMax

theorem le_zNum (z : 𝓡) : ‖B‖ ≤ w.zNum z := by
  cases w with
  | narrow => exact le_rfl
  | wide => rw [zNum]; split <;> tfast

theorem zNum_pos (z : 𝓡) : 0 < w.zNum z := bp'.trans_le (w.le_zNum _)

theorem zNum_le (z : 𝓡) : w.zNum z ≤ ‖emissionTimescale‖ := by
  cases w with
  | narrow => rw [zNum]; tfast
  | wide => rw [zNum]; split <;> tfast

@[simp] theorem zFar_narrow : narrow.zFar = ‖Ph‖ := rfl
@[simp] theorem zFar_wide : wide.zFar = ‖P‖ := rfl

theorem zFar_pos : 0 < w.zFar := by cases w <;> tfast

theorem le_zFar : ‖P‖ ≤ w.zFar := by cases w <;> tfast

theorem zFar_le : w.zFar ≤ ‖Ph‖ := by cases w <;> tfast

end Width

private theorem zden_pos (z : 𝓡) : 0 < min w.zFar (max 1 ‖z‖) :=
  lt_min w.zFar_pos (lt_max_of_lt_left zero_lt_one)

theorem zRate_lower (z : 𝓡) : ‖B‖ / w.zFar ≤ zRate w z := by
  refine le_min (le_trans (by cases w <;> tfast) w.rho_le_zMax) ?_
  exact div_le_div₀ (w.zNum_pos z).le (w.le_zNum _) (zden_pos w _) (min_le_left ..)

theorem zRate_pos (z : 𝓡) : 0 < zRate w z :=
  lt_of_lt_of_le (div_pos bp' w.zFar_pos) (zRate_lower w z)

theorem zRate_le (z : 𝓡) : zRate w z ≤ w.zMax := min_le_left ..

theorem zRate_lt_K (z : 𝓡) : zRate w z < ‖K‖ :=
  ((zRate_le w z).trans w.zMax_le).trans_lt (by tfast)

theorem le_zRate (z : 𝓡) : zRate .narrow z ≤ zRate w z :=
  min_le_min w.rho_le_zMax
    (div_le_div₀ (w.zNum_pos z).le (w.le_zNum z) (zden_pos w z)
      (min_le_min w.zFar_le le_rfl))

theorem zRate_le_wide (z : 𝓡) : zRate w z ≤ zRate .wide z := by
  cases w
  · exact le_zRate ..
  · exact le_rfl

theorem zRate_eq_of_le (h : ‖z‖ ≤ w.zNum z / w.zMax) : zRate w z = w.zMax := by
  apply min_eq_left
  rw [le_div_comm₀ w.zMax_pos (zden_pos w _)]
  exact (min_le_right ..).trans (max_le
    ((one_le_div w.zMax_pos).mpr ((w.zMax_le.trans bp.le).trans (w.le_zNum _))) h)

theorem zRate_eq (h : ‖z‖ ≤ ‖B‖ / w.zMax) : zRate w z = w.zMax :=
  zRate_eq_of_le w (h.trans (div_le_div_of_nonneg_right (w.le_zNum _) w.zMax_pos.le))

theorem zRate_eq_B (h : ‖z‖ ≤ ‖B‖) : zRate w z = w.zMax :=
  zRate_eq w (h.trans (le_div_self bp'.le w.zMax_pos w.zMax_le))

theorem zRate_eq_K (h : ‖z‖ ≤ ‖B‖ / ‖K‖) : zRate w z = w.zMax :=
  zRate_eq_B w (h.trans (by tfast))

@[simp] theorem zRate_zero : zRate w 0 = w.zMax :=
  zRate_eq_B w (norm_zero.trans_le bp'.le)

theorem inv_zRate_lt (h : w.zMax⁻¹ < ‖z‖) : (zRate w z)⁻¹ < ‖z‖ := by
  have h₁ : 1 < ‖z‖ := ((one_le_inv₀ w.zMax_pos).mpr w.zMax_le).trans_lt h
  rcases min_choice w.zMax (w.zNum z / min w.zFar (max 1 ‖z‖)) with h' | h'
  · rwa [zRate, h']
  · rw [zRate, h', inv_div]
    exact (div_lt_self (zden_pos w z) (bp.trans_le (w.le_zNum _))).trans_le
      ((min_le_right ..).trans (max_eq_right h₁.le).le)

namespace ZNear
variable {w}

theorem bound (h : ZNear w z z') : ‖z' - z‖ ≤ (zRate w z)⁻¹ := h

theorem of_small (h : ‖z' - z‖ ≤ w.zMax⁻¹) : ZNear w z z' :=
  h.trans ((inv_le_inv₀ w.zMax_pos (zRate_pos ..)).mpr (zRate_le ..))

theorem of_C (h : ‖z' - z‖ ≤ ‖C‖) : ZNear .narrow z z' :=
  of_small (h.trans C_eq.le)

theorem of_one (h : ‖z' - z‖ ≤ 1) : ZNear w z z' :=
  of_small (h.trans ((one_le_inv₀ w.zMax_pos).mpr w.zMax_le))

theorem of_K (h : ‖z' - z‖ ≤ ‖K‖⁻¹) : ZNear w z z' :=
  of_one (h.trans (by tfast))

theorem narrow (h : ZNear w z z') : ZNear .narrow z z' :=
  h.bound.trans ((inv_le_inv₀ (zRate_pos ..) (zRate_pos ..)).mpr (le_zRate ..))

theorem sub_lt (h : ZNear w z z') (hz : w.zMax⁻¹ < ‖z‖) : ‖z' - z‖ < ‖z‖ :=
  h.bound.trans_lt (inv_zRate_lt w hz)

theorem norm (h : ZNear w z z') (hz : w.zMax⁻¹ < ‖z‖) : ‖z'‖ = ‖z‖ := by
  have h' := h.sub_lt hz
  rw [← sub_add_cancel z' z, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h'.ne,
    max_eq_right h'.le]

theorem sign (h : ZNear w z z') (hz : w.zMax⁻¹ < ‖z‖) : z' < 0 ↔ z < 0 := by
  have h' := (h.sub_lt hz).not_ge
  constructor
  · intro hneg
    by_contra! hnon
    rw [norm_sub_rev] at h'
    exact h' (norm_mono hnon (by simp [hneg.le]))
  · intro hneg
    by_contra! hnon
    exact h' ((norm_neg z).ge.trans (norm_mono (neg_nonneg.mpr hneg.le)
      (neg_le_sub_iff_le_add.mpr (by simpa using hnon))))

theorem small (h : ZNear w z z') (hz : ‖z‖ ≤ w.zMax⁻¹) : ‖z'‖ ≤ w.zMax⁻¹ := by
  have hs : ‖z‖ ≤ ‖B‖ := hz.trans w.inv_zMax_lt.le
  rw [ZNear, zRate_eq_B w hs] at h
  exact um_pass h hz

/-- Both widths' rates are constant across a near shift of either width. -/
theorem rateAll (h : ZNear w z z') (u : Width) : zRate u z' = zRate u z := by
  rcases lt_or_ge w.zMax⁻¹ ‖z‖ with hz | hz
  · have he : u.zNum z' = u.zNum z := by
      cases u with
      | narrow => rfl
      | wide => simp only [Width.zNum, h.sign hz]
    rw [zRate, zRate, h.norm hz, he]
  · have hs := w.inv_zMax_lt.le
    rw [zRate_eq_B u (hz.trans hs), zRate_eq_B u ((h.small hz).trans hs)]

theorem rate (h : ZNear w z z') : zRate w z' = zRate w z := h.rateAll _

@[refl, simp] theorem refl (w) (z : 𝓡) : ZNear w z z :=
  of_one (by simp)

@[symm] theorem symm (h : ZNear w z z') : ZNear w z' z := by
  rw [ZNear, norm_sub_rev, h.rate]
  exact h

theorem trans (h : ZNear w z z') (h' : ZNear w z' u) : ZNear w z u := by
  rw [ZNear, h.rate] at h'
  exact um_trans h' h.bound

end ZNear

theorem zRate_shift (h : ‖z' - z‖ ≤ (zRate w z)⁻¹) : zRate w z' = zRate w z :=
  ZNear.rate h

/-! ## The earlier era -/

variable {s t : 𝓡}

theorem Era.mono (ht : Era t) (hs : s ≤ t) : Era s :=
  ht.imp fun _ h => ⟨h.1, hs.trans h.2⟩

theorem Era.of_le (ht : t ≤ -6 * emissionTimescale) : Era t :=
  ⟨0, norm_zero.trans_lt (by tfast), by simpa using ht⟩

theorem Era.shift_small (ht : Era t) (hs : ‖s - t‖ < ‖emissionTimescale‖) : Era s := by
  obtain ⟨r, hr, ht⟩ := ht
  refine ⟨r+(s - t), um_add_lt hr hs, ?_⟩
  rw [← add_assoc]
  exact (show s = t+(s - t) by abel).trans_le (add_le_add ht le_rfl)

theorem era_iff (hs : ‖s - t‖ < ‖emissionTimescale‖) : Era s ↔ Era t :=
  ⟨fun h => h.shift_small (by rwa [norm_sub_rev]), fun h => h.shift_small hs⟩

theorem Era.upper (ht : Era t) : t < -5 * emissionTimescale := by
  obtain ⟨s, hs, ht⟩ := ht
  have hs : s < emissionTimescale := lt_of_not_ge fun he => hs.not_ge (norm_mono (cpowN_pos _).le he)
  exact (ht.trans_lt (add_lt_add_of_le_of_lt le_rfl hs)).trans_eq (by ring)

theorem isClopen_era : IsClopen {t | Era t} :=
  clopen_of_stable (show 0 < ‖emissionTimescale‖ by tfast) (fun _ _ => Era.shift_small)

theorem isOpen_era : IsOpen {t | Era t} := isClopen_era.isOpen

theorem isClosed_era : IsClosed {t | Era t} := isClopen_era.isClosed

theorem eraRate_shift (hs : ‖s - t‖ < ‖emissionTimescale‖) : eraRate w s = eraRate w t := by
  unfold eraRate
  classical
  exact if_congr (and_congr_right (fun _ => era_iff hs)) rfl rfl

theorem eraRate_lower (t : 𝓡) : ‖eraR‖ ≤ eraRate w t := by
  unfold eraRate
  split
  · exact le_rfl
  · cases w <;> tfast

theorem eraRate_pos (t : 𝓡) : 0 < eraRate w t :=
  lt_of_lt_of_le (by tfast) (eraRate_lower ..)

theorem eraRate_le (t : 𝓡) : eraRate w t ≤ w.zMax := by
  unfold eraRate
  split
  · cases w <;> tfast
  · exact le_rfl

theorem Era.rate (ht : Era t) : eraRate .narrow t = ‖eraR‖ := ite_eq_left ⟨rfl, ht⟩

theorem eRate_pos (t z : 𝓡) : 0 < eRate w t z :=
  lt_min (zRate_pos ..) (eraRate_pos ..)

theorem eRate_le (t z : 𝓡) : eRate w t z ≤ zRate w z := min_le_left ..

theorem eRate_le_era (t z : 𝓡) : eRate w t z ≤ eraRate w t := min_le_right ..

theorem eRate_eq (t : 𝓡) (hz : ‖z‖ ≤ ‖B‖) : eRate w t z = eraRate w t := by
  rw [eRate, zRate_eq_B _ hz, min_eq_right (eraRate_le ..)]

@[simp] theorem eraRate_wide (t : 𝓡) : eraRate .wide t = 1 := by simp [eraRate]

@[simp] theorem eRate_wide (t z : 𝓡) : eRate .wide t z = zRate .wide z := by
  rw [eRate, eraRate_wide]
  exact min_eq_left (zRate_le ..)

theorem eraRate_of_not (ht : ¬Era t) : eraRate w t = w.zMax := by simp [eraRate, ht]

theorem eRate_of_not (ht : ¬Era t) (z) : eRate w t z = zRate w z := by
  rw [eRate, eraRate_of_not w ht, min_eq_left (zRate_le ..)]

/-! ## Interpolation-compatible rates -/

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X}

/-- Vary a constant rate from point to point, provided the new profile
persists throughout the interpolation interval and cap steps. -/
theorem Tile.RateOK.variableRate {v} {ρ : X → ℝ}
    (base : ∀ x ∈ b.dom, b.RateOK v (fun _ => ρ x))
    (along : ∀ x ∈ b.dom, ∀ s : 𝓡, ‖s‖ ≤ (ρ x)⁻¹ → x + s • v ∈ b.dom → ρ (x + s • v) ≤ ρ x)
    (stable : ∀ x ∈ b.dom, ∀ w ∈ b.cap, ∀ t : 𝓡, ‖t‖ < 1 → ρ (x + t • w) ≤ ρ x) :
    b.RateOK v ρ where
  pos x hx := (base x hx).pos x hx
  stable := stable
  step x hx := by
    obtain ⟨s, hs, h⟩ := (base x hx).step x hx
    refine ⟨s, hs, fun t ht => ⟨(h t ht).1, along x hx _ ?_ (h t ht).1⟩⟩
    exact um_mul_left (by simpa using norm_mono ht.1 ht.2) hs.le

private theorem rateMin {v} {p q : X → ℝ} (hp : b.RateOK v p) (hq : b.RateOK v q) :
    b.RateOK v (fun x => min (p x) (q x)) where
  pos x hx := lt_min (hp.pos x hx) (hq.pos x hx)
  step x hx := by
    rcases min_choice (p x) (q x) with h | h <;> simp only [h]
    · obtain ⟨s, hs, ht⟩ := hp.step x hx
      exact ⟨s, hs, fun t h => ⟨(ht t h).1, (min_le_left ..).trans (ht t h).2⟩⟩
    · obtain ⟨s, hs, ht⟩ := hq.step x hx
      exact ⟨s, hs, fun t h => ⟨(ht t h).1, (min_le_right ..).trans (ht t h).2⟩⟩
  stable x hx a ha t ht := min_le_min (hp.stable x hx a ha t ht) (hq.stable x hx a ha t ht)

namespace Panel
variable [Frame X] [Panel b]

theorem rate_emissionTimescale {r : ℝ} (hr : ‖emissionTimescale‖⁻¹ ≤ r) :
    b.RateOK Frame.et (fun _ => r) where
  pos _ hx := (Time.rateOK hr).pos _ (t_dom hx)
  step _ hx := by
    obtain ⟨s, hs, hg⟩ := (Time.rateOK hr).step _ (t_dom hx)
    exact ⟨s, hs, fun t ht => ⟨step_et_mem hx (by simpa using (hg t ht).1), le_rfl⟩⟩
  stable _ _ _ _ _ _ := le_rfl

theorem rate_sig : b.RateOK Frame.et (fun _ => ‖sig‖) := rate_emissionTimescale Time.le_sig

theorem rate_z {r : ℝ} (hr : 0 < r) : b.RateOK Frame.ez (fun _ => r) where
  pos _ _ := hr
  step _ hx :=
    ⟨_, norm_cpowN_log (inv_pos.mpr hr), fun _ _ => ⟨step_ez_mem hx _, le_rfl⟩⟩
  stable _ _ _ _ _ _ := le_rfl

theorem rate_tRate : b.RateOK Frame.et (fun _ => w.tRate) :=
  rate_emissionTimescale (Time.le_sig.trans w.sig_le_tRate)

theorem near_of_cap (x : X) {v : X} (hv : v ∈ b.cap) {t : 𝓡} (ht : ‖t‖ ≤ 1) :
    ZNear w (Frame.z x) (Frame.z (x + t • v)) := by
  apply ZNear.of_K
  exact step_z_cap _ hv ht

theorem rate_zRate : b.RateOK Frame.ez (fun x => zRate w (Frame.z x)) :=
  .variableRate (fun _ _ => rate_z (zRate_pos ..))
    (fun _ _ _ hs _ => (zRate_shift w (by simpa using hs)).le)
    (fun x _ _ hw _ ht => (near_of_cap w x hw ht.le).rate.le)

theorem rate_eraRate : b.RateOK Frame.ez (fun x => eraRate w (Frame.t x)) :=
  .variableRate (fun _ _ => rate_z (eraRate_pos ..))
    (fun _ _ _ _ _ => by simp)
    (fun x _ _ hv _ ht =>
      (eraRate_shift w ((step_t_cap x hv ht.le).trans_lt (by tfast))).le)

theorem rate_eRate : b.RateOK Frame.ez (fun x => eRate w (Frame.t x) (Frame.z x)) :=
  rateMin (rate_zRate w) (rate_eraRate w)

end Panel

end

/-! ## Envelope rates -/

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X}

variable {u φ : X →L[𝓡] 𝓡}

namespace Tile.PhaseOK

variable [Frame X] [Panel b]

theorem t (i : Label) : b.PhaseOK (Label.ω i • Frame.t) :=
  of_K (Label.norm_ω_le i) (fun _ => Panel.t_cap)

omit [Panel b] in
private theorem zOfCap (w : Width) (i : Label) (hb : ∀ v ∈ b.cap, ‖Frame.z v‖ ≤ ‖K‖⁻¹) :
    b.PhaseOK (-w.κ i • Frame.z) :=
  of_K ((norm_neg _).trans_le (w.norm_κ_le i)) hb

theorem z (w : Width) (i : Label) : b.PhaseOK (-w.κ i • Frame.z) :=
  zOfCap w i (fun _ => Panel.z_cap)

end Tile.PhaseOK

namespace TrigonometricField

variable {x : X}

variable {ρ : X → ℝ} {v : X} {f g : TrigonometricField b} {M : ℝ}

theorem Rate.modulate_pd (hf : Rate v ρ (modulate φ f))
    (hw : b.PhaseOK φ) (ok : b.RateOK v ρ) (y : X) :
    Rate v ρ (modulate φ (TrigonometricField.pd y f)) := by
  have h := hf.pd ok y
  rw [pd_modulate hw, map_add, map_smul] at h
  simpa only [add_sub_cancel_right] using h.sub (hf.smul (cI * φ y))

theorem Rate.modulate_promote (hf : Rate v ρ (modulate φ f))
    (hw : b.PhaseOK φ) (ok : b.RateOK v ρ) (hx : x ∈ b.dom)
    (h : ∀ t : 𝓡, ‖t‖ < (ρ x)⁻¹ → x + t • v ∈ b.dom → ‖f (x + t • v)‖ ≤ M) :
    RateAt v (ρ x) (modulate φ f) x M :=
  hf.promote ok hx fun t ht hx => (norm_modulate_apply hw ..).trans_le (h t ht hx)

theorem rateAt_plane {r : ℝ} (hw : b.PhaseOK φ) (hv : ‖φ v‖ ≤ r) (x : X) :
    RateAt v r (plane (b := b) φ) x 1 := by
  intro n
  rw [one_mul]
  induction n with
  | zero =>
    rw [pdn_zero, ← clip_apply (plane φ), plane_apply hw (b.clip_mem x), norm_wave, pow_zero]
  | succ n ih =>
    rw [pdn_succ, pd_plane hw, map_smul, smul_apply, norm_smul, pow_succ', norm_mul]
    simpa using mul_le_mul hv ih (norm_nonneg _) ((norm_nonneg _).trans hv)

theorem RateAt.modulate {r : ℝ} (hf : RateAt v r f x M)
    (hw : b.PhaseOK φ) (hv : ‖φ v‖ ≤ r) : RateAt v r (modulate φ f) x M :=
  one_mul M ▸ (rateAt_plane hw hv x).mul hf

theorem Rate.modulate (hf : Rate v ρ f)
    (hw : b.PhaseOK φ) (hv : ∀ x ∈ b.dom, ‖φ v‖ ≤ ρ x) :
    Rate v ρ (modulate φ f) :=
  hf.imp fun _ h x hx => (h x hx).modulate hw (hv x hx)

theorem RateAt.changeMod {r : ℝ} (hf : RateAt v r (TrigonometricField.modulate u f) x M)
    (hu : b.PhaseOK u) (hw : b.PhaseOK φ) (hv : ‖φ v - u v‖ ≤ r) :
    RateAt v r (TrigonometricField.modulate φ f) x M := by
  have h := hf.modulate (hw.add hu.neg) hv
  rwa [← modulate_add_phase (hw.add hu.neg) hu, neg_add_cancel_right] at h

/-! ### Specialize to temporal and axial envelopes -/

variable [Frame X]
open HarmonicTransfer.Frame

variable {w : Width}

theorem tenv_comm (w) (i j) (f : TrigonometricField b) : tenv i (zenv w j f) = zenv w j (tenv i f) :=
  modulate_comm ..

variable {i j : Label}

theorem tenv_zero_freq (hi : Label.ω i = 0) (f : TrigonometricField b) : tenv i f = f := by
  rw [tenv, hi, zero_smul 𝓡 (t (X := X)), modulate_zero_phase]

@[simp] theorem tenv_zero (f : TrigonometricField b) : tenv 0 f = f :=
  tenv_zero_freq (map_zero _) _

theorem TSlow.rate (hf : TSlow w i f) : Rate et (fun _ => w.tRate) (tenv i f) := hf

theorem tSlow_zero : TSlow w 0 f ↔ Rate et (fun _ => w.tRate) f := by rw [TSlow, tenv_zero]

theorem TSlow.one : TSlow w 0 (1 : TrigonometricField b) :=
  tSlow_zero.mpr (Rate.one (fun _ _ => w.tRate_pos.le))

theorem TSlow.zero : TSlow w i (0 : TrigonometricField b) := by rw [TSlow, map_zero]; exact Rate.zero

theorem zenv_zero_freq (hi : w.κ i = 0) (f : TrigonometricField b) : zenv w i f = f := by
  rw [zenv, hi, neg_zero, zero_smul 𝓡 (z (X := X)), modulate_zero_phase]

@[simp] theorem zenv_zero (w) (f : TrigonometricField b) : zenv w 0 f = f :=
  zenv_zero_freq (map_zero _) _

theorem ZSlow.fullRate (hf : ZSlow w i f) :
    Rate ez (fun x => eRate w (t x) (z x)) (zenv w i f) := hf

theorem ZSlow.rate (hf : ZSlow w i f) : Rate ez (fun x => zRate w (z x)) (zenv w i f) :=
  hf.fullRate.mono (fun _ _ => (eRate_pos ..).le) (fun _ _ => eRate_le ..)

theorem ZSlow.era (hf : ZSlow w i f) : Rate ez (fun x => eraRate w (t x)) (zenv w i f) :=
  hf.fullRate.mono (fun _ _ => (eRate_pos ..).le) (fun _ _ => eRate_le_era ..)

theorem ZSlow.merge (h : Rate ez (fun x => zRate w (z x)) (zenv w i f))
    (e : Rate ez (fun x => eraRate w (t x)) (zenv w i f)) : ZSlow w i f := by
  obtain ⟨A, h⟩ := h
  obtain ⟨B, e⟩ := e
  refine ⟨max A B, fun x hx => ?_⟩
  rcases min_choice (zRate w (z x)) (eraRate w (t x)) with h' | h' <;>
    simp only [eRate, h']
  · exact (h x hx).mono_amp (zRate_pos ..).le (le_max_left ..)
  · exact (e x hx).mono_amp (eraRate_pos ..).le (le_max_right ..)

theorem zSlow_zero : ZSlow w 0 f ↔ Rate ez (fun x => eRate w (t x) (z x)) f := by
  rw [ZSlow, zenv_zero]

theorem ZSlow.one : ZSlow w 0 (1 : TrigonometricField b) :=
  zSlow_zero.mpr (Rate.one (fun _ _ => (eRate_pos ..).le))

theorem ZSlow.zero : ZSlow w i (0 : TrigonometricField b) := by rw [ZSlow, map_zero]; exact Rate.zero

theorem TSlow.add (hf : TSlow w i f) (hg : TSlow w i g) : TSlow w i (f + g) := by
  rw [TSlow, map_add]; exact hf.rate.add hg

theorem TSlow.neg (hf : TSlow w i f) : TSlow w i (-f) := by
  rw [TSlow, map_neg]; exact hf.rate.neg

theorem TSlow.sub (hf : TSlow w i f) (hg : TSlow w i g) : TSlow w i (f - g) := by
  rw [TSlow, map_sub]; exact hf.rate.sub hg

theorem TSlow.smul (hf : TSlow w i f) (c : 𝓒) : TSlow w i (c • f) := by
  rw [TSlow, map_smul]; exact hf.rate.smul _

theorem ZSlow.add (hf : ZSlow w i f) (hg : ZSlow w i g) : ZSlow w i (f + g) := by
  rw [ZSlow, map_add]; exact hf.fullRate.add hg

theorem ZSlow.neg (hf : ZSlow w i f) : ZSlow w i (-f) := by
  rw [ZSlow, map_neg]; exact hf.fullRate.neg

theorem ZSlow.sub (hf : ZSlow w i f) (hg : ZSlow w i g) : ZSlow w i (f - g) := by
  rw [ZSlow, map_sub]; exact hf.fullRate.sub hg

theorem ZSlow.smul (hf : ZSlow w i f) (c : 𝓒) : ZSlow w i (c • f) := by
  rw [ZSlow, map_smul]; exact hf.fullRate.smul _

/-! ### On a panel: algebra and calculus -/

variable [Panel b]

theorem tenv_apply (i) (f : TrigonometricField b) (hx : x ∈ b.dom) :
    tenv i f x = wave (Label.ω i * t x) * f x :=
  modulate_apply (.t i) _ hx

@[simp] theorem norm_tenv_apply (i) (f : TrigonometricField b) (x : X) :
    ‖tenv i f x‖ = ‖f x‖ := norm_modulate_apply (.t i) ..

@[simp] theorem norm_tenv (i) (f : TrigonometricField b) : ‖tenv i f‖ = ‖f‖ := norm_modulate (.t i) _

theorem tenv_add (i j) (f : TrigonometricField b) : tenv (i + j) f = tenv i (tenv j f) := by
  rw [tenv, map_add, add_smul (Label.ω i) (Label.ω j) (t (X := X))]
  exact modulate_add_phase (.t i) (.t j) _

theorem tenv_mul (i j) (f g : TrigonometricField b) : tenv (i + j) (f * g) = tenv i f * tenv j g := by
  rw [tenv, map_add, add_smul (Label.ω i) (Label.ω j) (t (X := X))]
  exact modulate_mul (.t i) (.t j) ..

theorem tenv_neg_star (i) (f : TrigonometricField b) : tenv (-i) (star f) = star (tenv i f) := by
  rw [tenv, map_neg, neg_smul (Label.ω i) (t (X := X))]
  exact modulate_neg_star (.t i) _

omit [Panel b] in
theorem zenv_apply_of_cap (w) (i) (hb : ∀ v ∈ b.cap, ‖z v‖ ≤ ‖K‖⁻¹)
    (f : TrigonometricField b) (hx : x ∈ b.dom) :
    zenv w i f x = wave (-w.κ i * z x) * f x :=
  modulate_apply (.zOfCap w i hb) _ hx

theorem zenv_apply (w) (i) (f : TrigonometricField b) (hx : x ∈ b.dom) :
    zenv w i f x = wave (-w.κ i * z x) * f x :=
  zenv_apply_of_cap w i (fun _ => Panel.z_cap) _ hx

@[simp] theorem norm_zenv_apply (w) (i) (f : TrigonometricField b) (x : X) :
    ‖zenv w i f x‖ = ‖f x‖ := norm_modulate_apply (.z w i) ..

@[simp] theorem norm_zenv (w) (i) (f : TrigonometricField b) :
    ‖zenv w i f‖ = ‖f‖ := norm_modulate (.z w i) _

theorem zenv_add (w) (i j) (f : TrigonometricField b) : zenv w (i + j) f = zenv w i (zenv w j f) := by
  rw [zenv, map_add, neg_add, add_smul (-w.κ i) (-w.κ j) (z (X := X))]
  exact modulate_add_phase (.z w i) (.z w j) _

theorem zenv_mul (w) (i j) (f g : TrigonometricField b) :
    zenv w (i + j) (f * g) = zenv w i f * zenv w j g := by
  rw [zenv, map_add, neg_add, add_smul (-w.κ i) (-w.κ j) (z (X := X))]
  exact modulate_mul (.z w i) (.z w j) ..

theorem zenv_neg_star (w) (i) (f : TrigonometricField b) :
    zenv w (-i) (star f) = star (zenv w i f) := by
  rw [zenv, map_neg, neg_smul (-w.κ i) (z (X := X))]
  exact modulate_neg_star (.z w i) _

@[simp] theorem tenv_neg (i) (f : TrigonometricField b) : tenv (-i) (tenv i f) = f := by
  rw [← tenv_add, neg_add_cancel, tenv_zero]

@[simp] theorem tenv_neg' (i) (f : TrigonometricField b) : tenv i (tenv (-i) f) = f := by
  rw [← tenv_add, add_neg_cancel, tenv_zero]

theorem pd_tenv (v : X) (i) (f : TrigonometricField b) :
    pd v (tenv i f) = tenv i (pd v f + (cI * ((Label.ω i * t v : 𝓡) : 𝓒)) • f) :=
  pd_modulate (.t i) ..

theorem dz_tenv (i) (f : TrigonometricField b) : dz (tenv i f) = tenv i (dz f) := by
  rw [dz, pd_tenv, t_ez, mul_zero, map_zero, mul_zero, zero_smul 𝓒 f, add_zero]

theorem TSlow.mul (hf : TSlow w i f) (hg : TSlow w j g) : TSlow w (i + j) (f * g) := by
  rw [TSlow, tenv_mul]; exact hf.rate.mul hg

theorem TSlow.star (hf : TSlow w i f) : TSlow w (-i) (star f) := by
  rw [TSlow, tenv_neg_star]; exact hf.rate.star

@[simp] theorem zenv_neg (w) (i) (f : TrigonometricField b) : zenv w (-i) (zenv w i f) = f := by
  rw [← zenv_add, neg_add_cancel, zenv_zero]

@[simp] theorem zenv_neg' (w) (i) (f : TrigonometricField b) : zenv w i (zenv w (-i) f) = f := by
  rw [← zenv_add, add_neg_cancel, zenv_zero]

theorem pd_zenv (w) (v : X) (i) (f : TrigonometricField b) :
    pd v (zenv w i f) = zenv w i (pd v f + (cI * ((-w.κ i * z v : 𝓡) : 𝓒)) • f) :=
  pd_modulate (.z w i) ..

theorem dt_zenv (w) (i) (f : TrigonometricField b) : dt (zenv w i f) = zenv w i (dt f) := by
  rw [dt, pd_zenv, z_et, mul_zero, map_zero, mul_zero, zero_smul 𝓒 f, add_zero]

theorem ZSlow.mul (hf : ZSlow w i f) (hg : ZSlow w j g) : ZSlow w (i + j) (f * g) := by
  rw [ZSlow, zenv_mul]; exact hf.fullRate.mul hg

theorem ZSlow.star (hf : ZSlow w i f) : ZSlow w (-i) (star f) := by
  rw [ZSlow, zenv_neg_star]; exact hf.fullRate.star

theorem TSlow.pd (hf : TSlow w i f) (v : X) : TSlow w i (pd v f) :=
  hf.rate.modulate_pd (.t i) (Panel.rate_tRate w) v

theorem TSlow.rateAt (hf : TSlow w i f) (hx : x ∈ b.dom) :
    RateAt et w.tRate (tenv i f) x ‖f‖ := by
  simpa only [norm_tenv] using hf.rate.rateAt (Panel.rate_tRate w) hx

theorem isClosed_tSlow (w) (i) : IsClosed {f : TrigonometricField b | TSlow w i f} :=
  (isClosed_rate (Panel.rate_tRate w)).preimage (tenv i).continuous

theorem ZSlow.pd (hf : ZSlow w i f) (v : X) : ZSlow w i (pd v f) :=
  hf.fullRate.modulate_pd (.z w i) (Panel.rate_eRate w) v

theorem ZSlow.rateAt (hf : ZSlow w i f) (hx : x ∈ b.dom) :
    RateAt ez (zRate w (z x)) (zenv w i f) x ‖f‖ := by
  simpa only [norm_zenv] using hf.rate.rateAt (Panel.rate_zRate w) hx

theorem isClosed_zSlow (w) (i) : IsClosed {f : TrigonometricField b | ZSlow w i f} :=
  (isClosed_rate (Panel.rate_eRate w)).preimage (zenv w i).continuous

theorem dt_tenv (i) (f : TrigonometricField b) :
    dt (tenv i f) = tenv i (dt f + (cI * Label.ω i) • f) := by
  rw [dt, pd_tenv, t_et, mul_one]

theorem dz_zenv (w) (i) (f : TrigonometricField b) :
    dz (zenv w i f) = zenv w i (dz f - (cI * w.κ i) • f) := by
  rw [dz, pd_zenv, z_ez, mul_one, map_neg, mul_neg, neg_smul (cI * w.κ i) f,
    ← sub_eq_add_neg]

/-! ### Estimates -/

theorem TSlow.promote (hf : TSlow w i f) (hx : x ∈ b.dom)
    (h : ∀ t', ‖t' - t x‖ < w.tRate⁻¹ → t' ∈ timeTile.dom → ‖f (setT x t')‖ ≤ M) :
    RateAt et w.tRate (tenv i f) x M := by
  refine hf.rate.modulate_promote (.t i) (Panel.rate_tRate w) hx fun s hs hx' => ?_
  have ht : t x + s ∈ timeTile.dom := by simpa using Panel.t_dom hx'
  simpa [setT] using h _ (by simpa using hs) ht

theorem ZSlow.promote (hf : ZSlow w i f) (hx : x ∈ b.dom)
    (h : ∀ z', ZNear w (z x) z' → ‖f (setZ x z')‖ ≤ M) :
    RateAt ez (zRate w (z x)) (zenv w i f) x M := by
  refine hf.rate.modulate_promote (.z w i) (Panel.rate_zRate w) hx fun s hs _ => ?_
  simpa [setZ] using h (z x + s) (by simpa [ZNear] using hs.le)

theorem TSlow.dt_add (hf : TSlow w i f) (hx : x ∈ b.dom)
    (h : ∀ t', ‖t' - t x‖ < w.tRate⁻¹ → t' ∈ timeTile.dom → ‖f (setT x t')‖ ≤ M) :
    ‖(dt f + (cI * Label.ω i) • f) x‖ ≤ w.tRate * M := by
  rw [← norm_tenv_apply i, ← dt_tenv, mul_comm]
  simpa only [pdn_one, pow_one] using hf.promote hx h 1

theorem ZSlow.dz_sub (hf : ZSlow w i f) (hx : x ∈ b.dom)
    (h : ∀ z', ZNear w (z x) z' → ‖f (setZ x z')‖ ≤ M) :
    ‖(dz f - (cI * w.κ i) • f) x‖ ≤ zRate w (z x) * M := by
  rw [← norm_zenv_apply w i, ← dz_zenv, mul_comm]
  simpa only [pdn_one, pow_one] using hf.promote hx h 1

theorem TSlow.norm_dt_add (hf : TSlow w i f) :
    ‖dt f + (cI * Label.ω i) • f‖ ≤ w.tRate * ‖f‖ :=
  norm_le fun _ hx => hf.dt_add hx (fun _ _ _ => norm_apply_le ..)

theorem ZSlow.norm_dz_sub (hf : ZSlow w i f) :
    ‖dz f - (cI * w.κ i) • f‖ ≤ w.zMax * ‖f‖ :=
  norm_le fun _ hx => (hf.dz_sub hx (fun _ _ => norm_apply_le ..)).trans
    (mul_le_mul_of_nonneg_right (zRate_le w _) (norm_nonneg _))

/-! ### Widening -/

open Width

omit [Panel b] in
theorem TSlow.widen (hf : TSlow .narrow i f) : TSlow w i f :=
  hf.rate.mono (fun _ _ => narrow.tRate_pos.le) (fun _ _ => w.sig_le_tRate)

theorem RateAt.shiftZ {w' : Width} {r : ℝ}
    (h : RateAt ez r (zenv w i f) x M)
    (hh : ‖w'.κ j - w.κ i‖ ≤ r) :
    RateAt ez r (zenv w' j f) x M := by
  refine h.changeMod (.z w i) (.z w' j) ?_
  change ‖-w'.κ j * z (ez : X) - -w.κ i * z (ez : X)‖ ≤ _
  rwa [z_ez, mul_one, mul_one, neg_sub_neg, norm_sub_rev]

theorem RateAt.widenZ (h : RateAt ez (zRate .narrow (z x)) (zenv .narrow i f) x M) :
    RateAt ez 1 (zenv w i f) x M := by
  have h := h.mono (zRate_pos ..).le ((zRate_le _ _).trans narrow.zMax_le) le_rfl
  exact h.shiftZ (w.norm_κ_sub_k i)

omit [Panel b] in
theorem zSlow_wide : ZSlow .wide i f ↔
    Rate ez (fun x => zRate .wide (z x)) (zenv .wide i f) := by
  simp only [ZSlow, eRate_wide]

theorem ZSlow.widen (hf : ZSlow .narrow i f)
    (h : i ≠ 0 → ∀ x ∈ b.dom, ‖B‖ < ‖z x‖ → f x = 0) : ZSlow w i f := by
  -- Away from the core use vanishing; inside absorb the axial carrier
  -- shift in the wider bandwidth.
  cases w with
  | narrow => exact hf
  | wide =>
    rw [zSlow_wide]
    obtain rfl | hi := eq_or_ne i 0
    · simpa using hf.rate.mono (fun _ _ => (zRate_pos ..).le)
        (τ := fun x => zRate .wide (z x)) (fun _ _ => le_zRate ..)
    refine ⟨‖f‖, fun x hx => ?_⟩
    rcases le_or_gt ‖z x‖ ‖B‖ with he | he
    · dsimp only; rw [zRate_eq_B _ he]; exact (hf.rateAt hx).widenZ
    · have hz : RateAt ez 1 (zenv .wide i f) x 0 := by
        apply RateAt.widenZ
        refine hf.promote hx fun z' hz => ?_
        rw [h hi _ (Panel.setZ_dom hx), norm_zero]
        rwa [z_setZ, hz.norm (narrow.inv_zMax_lt.trans he)]
      intro n
      refine (hz n).trans ?_
      rw [zero_mul]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg (zRate_pos ..).le n)

end TrigonometricField
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
