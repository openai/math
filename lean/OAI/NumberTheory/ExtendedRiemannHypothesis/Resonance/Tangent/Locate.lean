module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Psi
public import OAI.NumberTheory.Transcendence.Tensor.Price
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Tactic

/-!
# Numerical localization

Here we prove t:loc's numerical core: the affine bound is dominated
globally, and possible shallowness against the bound is confined to a
zone which is additive in the degree. Profiles are measured in units of
the small parameter c.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

/-- Affine comparison bound (ℓᵢ), additive in (degree, momentum). -/
def aff (i : ℕ) (P : Plane) : ℝ :=
  l.A * P 0 + i * l.C - p.kappa * (2 * p.T * P 0 + P 1)

/-- Deviation in horizontal coordinate per degree. -/
def dev (i : ℕ) (P : Plane) : ℝ := |P 0 / i - l.t0|

/-- Possible shallowness zone for an expression at positive degree i. -/
def zone (i : ℕ) : Set Plane :=
  {P | l.dev i P < p.w0 ∧ -(2 * p.T) * P 0 ≤ P 1 ∧ P 1 < p.U * P 0}

/-- Wider strip; remainders in symbolic splits will be deep throughout it. -/
def strip (i : ℕ) : Set Plane :=
  {P | l.dev i P ≤ (p.B ^ 3)⁻¹ / 2}

/-- Signed depth penalty distinguishing the two pieces of a symbolic split. -/
def penalty (i : ℕ) (P : Plane) : ℝ :=
  p.B ^ 20 * (l.dev i P - (p.B ^ 3)⁻¹)

theorem aff_add (i j : ℕ) (P Q : Plane) :
    l.aff (i + j) (P + Q) = l.aff i P + l.aff j Q := by
  unfold aff
  push_cast
  simp only [PiLp.add_apply]
  ring

variable {l} {i j : ℕ} {P Q : Plane}

private theorem dev_eq (hi : 1 ≤ i) :
    l.dev i P = |P 0 - i * l.t0| / i := by
  have h : 0 < (i : ℝ) := by positivity
  unfold dev
  rw [← abs_of_pos h, ← abs_div]
  rw [abs_of_pos h, sub_div, mul_div_cancel_left₀ _ h.ne']

theorem add_mem_zone (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hP : P ∈ l.zone i) (hQ : Q ∈ l.zone j) :
    P + Q ∈ l.zone (i + j) := by
  rcases hP with ⟨hP, h₁, h₂⟩
  rcases hQ with ⟨hQ, h₃, h₄⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [dev_eq (by omega), div_lt_iff₀ (by positivity)]
    rw [dev_eq hi, div_lt_iff₀ (by positivity)] at hP
    rw [dev_eq hj, div_lt_iff₀ (by positivity)] at hQ
    rw [PiLp.add_apply, Nat.cast_add, add_mul, add_sub_add_comm, mul_add]
    exact (abs_add_le ..).trans_lt (add_lt_add hP hQ)
  · simp only [PiLp.add_apply]; linarith
  · simp only [PiLp.add_apply]; linarith

private theorem in_band (h : l.dev i P < 2 * (p.B ^ 3)⁻¹) :
    P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2) := by
  have hd : |P 0 / i - l.t0| < p.eta / 2 :=
    h.trans_le (by pulse_bound p)
  obtain ⟨lo, hi⟩ := abs_lt.mp hd
  exact ⟨by linarith [l.t0_mem.1], by linarith [l.t0_mem.2]⟩

theorem zone_strip : l.zone i ⊆ l.strip i := by
  rintro P ⟨h, -⟩
  exact le_trans h.le (by pulse_bound p)

theorem zone_band (h : P ∈ l.zone i) : P 0 / i ∈ Set.Icc 1 (q : ℝ) := by
  obtain ⟨_, _⟩ := in_band (h.1.trans_le (by pulse_bound p))
  exact ⟨by linarith [p.eta_pos], by linarith [p.eta_pos]⟩

theorem strip_penalty (h : P ∈ l.strip i) : p.B ^ 4 ≤ -l.penalty i P := by
  unfold penalty
  change l.dev i P ≤ _ at h
  pulse_bound p [h]

theorem hz_one {x : ℝ} (hi : 1 ≤ i) (hx : 1 ≤ x / i) : 1 ≤ x :=
  le_trans (by simpa using (show (1 : ℝ) ≤ i from by exact_mod_cast hi))
    ((le_div_iff₀ (by positivity)).mp hx)

theorem zone_one (hi : 1 ≤ i) (h : P ∈ l.zone i) : 1 ≤ P 0 :=
  hz_one hi (zone_band h).1

theorem slope_decomp (hi : 1 ≤ i) :
    l.aff i P = i * (l.A * (P 0 / i) + l.C) -
      p.kappa * (2 * p.T * P 0 + P 1) := by
  have h : 0 < (i : ℝ) := by positivity
  unfold aff
  field_simp

private theorem aff_support (hi : 1 ≤ i) (hin : P 0 / i ∈ Set.Icc 1 (q : ℝ)) :
    l.aff i P + p.kappa * (2 * p.T * P 0 + P 1) ≤ i * p.psi (P 0 / i) := by
  rw [slope_decomp hi, sub_add_cancel]
  exact mul_le_mul_of_nonneg_left (l.support _ hin) (by positivity)

theorem zone_aff (hi : 1 ≤ i) (hik : i ≤ p.k) (h : P ∈ l.zone i) :
    l.aff i P ≤ p.B ^ 2 := by
  have hin := zone_band h
  have htilt : 0 ≤ p.kappa * (2 * p.T * P 0 + P 1) :=
    mul_nonneg p.kappa_pos.le (by linarith [h.2.1])
  apply le_trans ((le_add_of_nonneg_right htilt).trans (aff_support hi hin))
  have hψ : p.psi (P 0 / i) ≤ q := p.psi_cover.1 _ hin
  pulse_bound p [hik, hψ]

private theorem tilt_horiz : p.kappa * p.T = p.sigma :=
  div_mul_cancel₀ _ p.T_pos.ne'

private theorem aff_global :
    l.aff i P ≤ |P 0| + p.kappa * max 0 (-p.T * P 0 - P 1) := by
  have hs : |l.A - p.sigma| ≤ 1 := by
    have : p.sigma ≤ 1 := by pulse_bound p
    rw [abs_le]
    exact ⟨by linarith [l.A_mem.1], by linarith [l.A_mem.2, p.sigma_pos]⟩
  calc
    _ = (l.A - p.sigma) * P 0 + i * l.C + p.kappa * (-p.T * P 0 - P 1) := by
      unfold aff
      rw [← tilt_horiz]
      ring
    _ ≤ _ := by
      apply add_le_add _ (mul_le_mul_of_nonneg_left (le_max_right ..) p.kappa_pos.le)
      apply le_trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) l.C_nonpos))
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hs

private theorem penalty_far (hi : 1 ≤ i) (hik : i ≤ p.k)
    (h : 2 * (p.B ^ 3)⁻¹ ≤ l.dev i P) :
    |P 0| + p.zeta ≤ l.penalty i P := by
  have hx : |P 0| ≤ i * (l.dev i P + q) := by
    have ht : |l.t0| ≤ q := by
      rw [abs_of_pos (by linarith [l.t0_mem.1, p.eta_pos])]
      linarith [l.t0_mem.2, p.eta_pos]
    rw [dev_eq hi, mul_add, mul_div_cancel₀ _ (by positivity)]
    have := abs_add_le (P 0 - i * l.t0) (i * l.t0)
    rw [sub_add_cancel, abs_mul, Nat.abs_cast] at this
    exact this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity)))
  unfold penalty
  pulse_bound p [hi, hik, hx, h]

/-- **Localization** (numerical core of t:loc). Against a profile d which
dominates both the common wall and the curved band, the positive penalty
pays for tilted affine depth everywhere. If shallow, the momentum must be
in the zone. Only the pointwise profile hypotheses at P are needed. -/
theorem locate (hi : 1 ≤ i) (hik : i ≤ p.k) {d : ℝ}
    (hwall : p.W * max 0 (-p.T * P 0 - P 1) ≤ d)
    (hband : P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2) →
      i * p.psi (P 0 / i) ≤ d)
    (hshallow : d + max 0 (l.penalty i P) < l.aff i P + p.zeta) :
    l.aff i P ≤ d + max 0 (l.penalty i P) ∧ P ∈ l.zone i := by
  -- The localization penalty itself confines us to a rough band.
  have hnear : l.dev i P < 2 * (p.B ^ 3)⁻¹ := by
    by_contra! h
    have hpaid := (penalty_far hi hik h).trans (le_max_right 0 _)
    have hpaid' : p.kappa * max 0 (-p.T * P 0 - P 1) ≤ d :=
      le_trans (mul_le_mul_of_nonneg_right (by pulse_bound p) (le_max_left ..)) hwall
    linarith [aff_global (l := l) (i := i) (P := P)]
  have hs : d < l.aff i P + p.zeta :=
    lt_of_le_of_lt (le_add_of_nonneg_right (le_max_left ..)) hshallow
  have hin := in_band hnear
  specialize hband hin
  have hin' : P 0 / i ∈ Set.Icc 1 (q : ℝ) :=
    ⟨by linarith [hin.1, p.eta_pos], by linarith [hin.2, p.eta_pos]⟩
  have hone := hz_one hi hin'.1
  -- The wall bounds the slope from below; consequently the tilt is a loss.
  have hlo : -(2 * p.T) * P 0 ≤ P 1 := by
    by_contra! h
    have hwall' : p.T * P 0 ≤ max 0 (-p.T * P 0 - P 1) :=
      le_trans (by linarith) (le_max_right ..)
    refine (not_le_of_gt hs) (le_trans ?_ hwall)
    refine le_trans (add_le_add aff_global le_rfl) ?_
    rw [abs_of_pos (by linarith : 0 < P 0)]
    pulse_bound p [hone, hwall']
  have htn : 0 ≤ p.kappa * (2 * p.T * P 0 + P 1) :=
    mul_nonneg p.kappa_pos.le (by linarith)
  have htilt := (aff_support (l := l) hi hin').trans hband
  constructor
  · linarith [le_max_left (0 : ℝ) (l.penalty i P)]
  refine ⟨?_, hlo, ?_⟩
  -- Curvature now tightens the band.
  · by_contra! h
    have hgap := l.gap _ hin' h
    have hbad : l.aff i P + p.zeta ≤ i * p.psi (P 0 / i) := by
      have hζ := p.zeta_pos
      have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
      rw [slope_decomp hi]
      linear_combination (i : ℝ) * hgap + p.zeta * hi' + htn
    exact (not_le_of_gt hs) (hbad.trans hband)
  -- The loss due to tilting bounds the slope from above.
  · have hr : P 1 < p.zeta / p.kappa := by
      rw [lt_div_iff₀ p.kappa_pos]
      have : 0 ≤ p.kappa * (2 * p.T * P 0) := by
        have := p.kappa_pos
        have := p.T_pos
        positivity
      linarith
    exact hr.trans_le (by pulse_bound p [hone])

/-! ### The degree-zero controller -/

/-- The support estimate used for controller entries. -/
def ctrl (p : Params q) (P : Plane) := p.B ^ 6000 * (|P 0| + max (-P 1) 0)

/-- A controller momentum in this zone gives negligible horizontal perturbation. -/
def ctrlZone (p : Params q) : Set Plane :=
  {P | ctrl p P < p.B ^ 4}

private theorem aff_ctrl :
    l.aff 0 P ≤ 2 * (|P 0| + max (-P 1) 0) := by
  calc
    _ ≤ _ := aff_global
    _ ≤ |P 0| + p.kappa * (p.T * |P 0| + max (-P 1) 0) := by
      apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ p.kappa_pos.le)
      have hT := p.T_pos
      refine max_le (add_nonneg (mul_nonneg hT.le (abs_nonneg _)) (le_max_right ..)) ?_
      rw [neg_mul, ← mul_neg, sub_eq_add_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left (neg_le_abs _) hT.le) (le_max_left ..)
    _ ≤ _ := by
      rw [mul_add, ← mul_assoc, tilt_horiz]
      have hσ : p.sigma ≤ 1 := by pulse_bound p
      have hκ : p.kappa ≤ 2 := by pulse_bound p
      linear_combination |P 0| * hσ + (max (-P 1) 0) * hκ

theorem ctrl_dominates : l.aff 0 P ≤ ctrl p P :=
  le_trans aff_ctrl (mul_le_mul_of_nonneg_right (by pulse_bound p) (by positivity))

theorem ctrl_dominates' (h : P ∉ ctrlZone p) :
    l.aff 0 P + p.zeta ≤ ctrl p P := by
  apply le_trans (add_le_add aff_ctrl le_rfl)
  have hc : p.B ^ 4 ≤ ctrl p P := le_of_not_gt h
  pulse_bound p unfold [ctrl] [hc]

private theorem ctrl_small (h : P ∈ ctrlZone p) : |P 0| ≤ p.w0 := by
  change ctrl p P < _ at h
  pulse_bound p unfold [ctrl] [h]

private theorem ctrl_aff (h : P ∈ ctrlZone p) : l.aff 0 P ≤ 1 := by
  apply le_trans aff_ctrl
  change ctrl p P < _ at h
  pulse_bound p unfold [ctrl] [h]

/-- A zone slightly enlarged to absorb the controller in one step. -/
def buffer (l : Tangent p p.psi) (i : ℕ) : Set Plane :=
  {P | l.dev i P ≤ 2 * p.w0 ∧ l.aff i P ≤ 1 + p.B ^ 2}

private theorem dev_shift (hi : 1 ≤ i) :
    |l.dev i (P + Q) - l.dev i Q| ≤ |P 0| := by
  apply (abs_abs_sub_abs_le_abs_sub ..).trans
  rw [sub_sub_sub_cancel_right, PiLp.add_apply, add_div, add_sub_cancel_right, abs_div,
    Nat.abs_cast]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast hi)

theorem ctrl_add_buffer (hi : 1 ≤ i) (hik : i ≤ p.k)
    (hc : P ∈ ctrlZone p) (hQ : Q ∈ l.zone i) : P + Q ∈ l.buffer i := by
  constructor
  · have := (dev_shift (l := l) (Q := Q) hi).trans (ctrl_small hc)
    linarith [hQ.1, (abs_le.mp this).2]
  · have he := aff_add l 0 i P Q
    rw [zero_add] at he
    rw [he]
    exact add_le_add (ctrl_aff hc) (zone_aff hi hik hQ)

private theorem zero_ctrlZone : (0 : Plane) ∈ ctrlZone p := by
  have := p.B_pos
  simp [ctrlZone, ctrl, pow_pos this]

theorem zone_buffer (hi : 1 ≤ i) (hik : i ≤ p.k) : l.zone i ⊆ l.buffer i :=
  fun P h => zero_add P ▸ ctrl_add_buffer hi hik zero_ctrlZone h

theorem buffer_shift (hi : 1 ≤ i) (hc : P ∈ ctrlZone p)
    (h : P + Q ∈ l.buffer i) : Q ∈ l.strip i := by
  have := (dev_shift (l := l) (Q := Q) hi).trans (ctrl_small hc)
  have hQ : l.dev i Q ≤ 3 * p.w0 := by
    linarith [h.1, (abs_le.mp this).1]
  exact hQ.trans (by pulse_bound p)

theorem buffer_strip : l.buffer i ⊆ l.strip i :=
  fun _ h => h.1.trans (by pulse_bound p)

theorem buffer_paid (h : P ∈ l.buffer i) : l.aff i P + p.zeta ≤ p.B ^ 4 :=
  le_trans (add_le_add h.2 le_rfl) (by pulse_bound p)

theorem zone_paid (hi : 1 ≤ i) (hik : i ≤ p.k) (h : P ∈ l.zone i) :
    l.aff i P + p.zeta ≤ p.B ^ 4 :=
  buffer_paid (zone_buffer hi hik h)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
