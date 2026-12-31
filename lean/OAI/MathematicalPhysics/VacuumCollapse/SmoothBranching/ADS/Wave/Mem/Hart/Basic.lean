module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Chamber scales and bookkeeping

Transverse oscillator system (ADS, hmem). Basic estimates, in particular
for the ratios of widths in an allowed chamber. `Pairing.Sound` records a
convenient set of consequences. It does not depend on a particular choice
of tuning parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow
open ZoomCalc

section

variable [Zoom]

/-- Broad cutoff in oscillator **level**, used for Galerkin arguments. -/
def ceiling : K := mon (-20)

/-- Loss budget adapted to the main pair, still small compared with the outer scales. -/
abbrev mist : Ultra.Budget := ksubpow halo

structure Parameters.Fits (c : Parameters) : Prop where
  kit : c.kit.Plain
  margin : c.margin ≺ₖ 1

namespace Pairing

variable (p : Pairing)

/-- Broad screen unit, for width comparisons. -/
def screen : K := p.width .broad 0

/-- Narrow screen unit, relative to the broad one. -/
def ratio : K := p.width .narrow 0 / p.screen

structure Uniform (primary : Bool) : Prop where
  freq (i) : i ∈ present primary → ∀ ψ, p.f i ψ = p.f i 0
  mass (i) : i ∈ active primary → ∀ ψ, p.m i ψ = p.m i 0

/-- Working bounds for a chamber. -/
structure Sound (primary : Bool) : Prop where
  r_pos : 0 < p.R
  r : p.R ≐ₖ[mist] 1
  freq {i} : i ∈ present primary → Slow (p.f i)
  freq_pos {i} : i ∈ present primary → ∀ ψ, 0 < p.f i ψ
  mass {i} : i ∈ active primary → Slow (p.m i)
  mass_pos {i} : i ∈ active primary → ∀ ψ, 0 < p.m i ψ
  total (side) :
    ∑ i ∈ (active primary).filter (·.side == side), integralZ circleZ (p.m i) = 1
  freq_near {i} : i ∈ active primary →
    ∀ ψ, p.f i ψ - p.f i 0 ≲ₖ tol * p.f i 0
  mass_near {i} : i ∈ active primary → ∀ ψ, p.m i ψ - p.m i 0 ≲ₖ tol
  mass_main (side ψ) : p.m (.main side) ψ - 1 ≲ₖ mu
  mass_outer (o ψ) : primary = false → p.m (.outer o) ψ ≐ₖ mu
  screen : p.screen ≐ₖ[mist] 1
  ratio_lo : slip * slipRoot ≲ₖ p.ratio
  ratio_hi : p.ratio ≲ₖ slip / slipRoot
  ratio_unit : primary = false → p.ratio - slip ≲ₖ tol * slip
  width_outer (o ψ) : primary = false → p.width (.outer o) ψ / p.screen ≐ₖ halo

  radius : primary = false → p.R = 1
  unit : primary = false → p.screen - 1 ≲ₖ tol
  sat_lo : primary = false → ∀ ψ, K.logSize ^ 100 ≤ p.f .sat ψ
  sat_hi : primary = false → ∀ ψ, p.f .sat ψ ≤ mon (-1/10)
  unmod : primary = true → p.Uniform primary

end Pairing

end

/-! ## Species -/

theorem narrow_active (primary : Bool) : Species.narrow ∈ active primary := by
  cases primary <;> simp [active]

theorem broad_active (primary : Bool) : Species.broad ∈ active primary := by
  cases primary <;> simp [active]

theorem outer_active (o : Outer) : Species.outer o ∈ active false := by
  simp [active]

theorem main_active (primary side : Bool) : Species.main side ∈ active primary := by
  cases side
  · exact narrow_active _
  · exact broad_active _

theorem sat_inactive (primary : Bool) : Species.sat ∉ active primary := by
  cases primary <;> simp [active]

theorem present_of_active {primary i} (h : i ∈ active primary) : i ∈ present primary := by
  cases primary
  · simp [present]
  · exact h

theorem present_false (i : Species) : i ∈ present false := by simp [present]

theorem sat_present : Species.sat ∈ present false := present_false _

theorem active_cases {primary i} (h : i ∈ active primary) :
    i = .narrow ∨ i = .broad ∨ (primary = false ∧ ∃ o, i = .outer o) := by
  cases i with
  | narrow => exact Or.inl rfl
  | broad => exact Or.inr (Or.inl rfl)
  | outer o =>
    cases primary
    · exact Or.inr (Or.inr ⟨rfl, o, rfl⟩)
    · simp [active] at h
  | sat => exact (sat_inactive _ h).elim

theorem present_cases {primary i} (h : i ∈ present primary) :
    i ∈ active primary ∨ (primary = false ∧ i = .sat) := by
  cases primary
  · simp [active]
    exact (em _).symm
  · left
    exact h

theorem filter_active_true (b : Bool) :
    (active true).filter (·.side == b) = {.main b} := by
  cases b <;> decide

theorem filter_active_false (b : Bool) :
    (active false).filter (·.side == b) =
    {.main b, .outer (b, false), .outer (b, true)} := by
  cases b <;> decide

theorem filter_opposite (primary b : Bool) :
    (active primary).filter (·.side ≠ b) = (active primary).filter (·.side == !b) := by
  apply Finset.filter_congr
  intro i _
  cases b <;> cases i.side <;> decide

theorem main_ne_outer (b : Bool) (o : Outer) : Species.main b ≠ .outer o := by
  cases b <;> intro h <;> cases h

theorem sum_filter_active_true {M : Type*} [AddCommMonoid M] (b : Bool) (f : Species → M) :
    ∑ i ∈ (active true).filter (·.side == b), f i = f (.main b) := by
  rw [filter_active_true, Finset.sum_singleton]

theorem sum_filter_active_false {M : Type*} [AddCommMonoid M] (b : Bool) (f : Species → M) :
    ∑ i ∈ (active false).filter (·.side == b), f i =
    f (.main b) + (f (.outer (b, false)) + f (.outer (b, true))) := by
  rw [filter_active_false, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp
    cases b <;> decide
  · simp [main_ne_outer]

variable [Zoom]

/-! ## Scales -/

theorem halo_mist : 1 ≺ₖ[mist] halo :=
  KHuge.strict_subpow halo_large

theorem mist_le_haze : mist ≤ haze := by
  kgrow [halo_pos, halo_mist, haze_halo]

theorem slip_tiny : slip ≺ₖ 1 := by
  kgrow [show KHuge slip⁻¹ from slip_large]

theorem slip_mist : slip ≐ₖ[mist] 1 := by
  have h : slip⁻¹ ≲ₖ[mist] 1 := by
    rw [KHuge.bound_subpow_iff halo_large, abs_of_pos (inv_pos.mpr slip_pos), abs_one]
    simpa only [one_pow, mul_one] using fun n => (slip_small n).le
  kgrow [h, slip_tiny, slip_pos]

theorem slipRoot_tiny : slipRoot ≺ₖ 1 := by kgrow [slipRoot_pow, slip_tiny]
theorem slipRoot_mist : slipRoot ≐ₖ[mist] 1 := by kgrow [slipRoot_pow, slip_mist]

theorem mu_pos : 0 < mu := inv_pos.mpr (K.sqrt_pos.mpr halo_pos)
theorem mu_tiny : mu ≺ₖ 1 := by unfold mu; kgrow [halo_pos, halo_mist]
theorem mu_sq : mu^2 = halo⁻¹ := by rw [mu, inv_pow, K.sq_sqrt halo_pos.le]

private theorem arg_ok :
    ExpOK (-K.log K.logSize / 20) ∧ ExpOK (-(-K.log K.logSize / 20)) := by
  have h : 0 < K.log K.logSize := by simpa using log_large K.real_lt_logSize 0
  exact ⟨.of_le (.log K.logSize) (by linarith), .of_le (.log K.logSize) (by linarith)⟩

theorem tol_pos : 0 < tol := (K.exp_pos_iff arg_ok.1).mpr arg_ok.2

theorem tol_pow : tol^20 = K.logSize⁻¹ := by
  rw [← K.exp_log (pow_pos tol_pos 20), ← K.exp_log (inv_pos.mpr K.logSize_pos),
    K.log_pow, tol, K.log_exp arg_ok.1 tol_pos, K.log_inv]
  norm_num
  congr 1
  ring

theorem tol_haze : tol ≺ₖ[haze] 1 := by kgrow [tol_pow]

theorem tol_tiny : tol ≺ₖ 1 := by kgrow [tol_haze]

theorem mu_haze : mu ≐ₖ[haze] 1 := by
  kgrow [mu_sq, haze_halo, halo_mist, mist_le_haze]

theorem tol_mu : tol ≺ₖ mu := by kgrow [tol_haze, mu_haze]

/-- Collected hints for `kgrow`; for speed one may want individual lemmas. -/
theorem rates :
    0 < halo ∧ 1 ≺ₖ[mist] halo ∧ halo ≲ₖ[haze] 1 ∧
    mist ≤ haze ∧
    0 < mu ∧ mu ^ 2 ≐ₖ halo⁻¹ ∧
    0 < slipRoot ∧ slipRoot ≺ₖ 1 ∧ slipRoot ≐ₖ[mist] 1 ∧
    0 < slip ∧ slipRoot ^ 8 ≐ₖ slip ∧
    0 < tol ∧ tol ≺ₖ[haze] 1 :=
  ⟨halo_pos, halo_mist, haze_halo, mist_le_haze,
    mu_pos, by rw [mu_sq], slipRoot_pos, slipRoot_tiny, slipRoot_mist,
    slip_pos, by rw [slipRoot_pow], tol_pos, tol_haze⟩

theorem ceiling_price : ExactPrice (-20) ceiling := .mon _

/-! ## Consequences -/

/-- Frequency and width perturbation. -/
theorem width_stable {x y f g δ : K}
    (hx : 0 < x) (hy : 0 < y) (hg : 0 < g)
    (h : x^2 * f = y^2 * g) (hd : δ ≺ₖ 1) (hf : f - g ≲ₖ δ * g) :
    x - y ≲ₖ δ * y := by
  have e : f ≐ₖ g := by kgrow [hf, hd]
  have hr : (x-y) * ((x+y) * f) = -(y^2 * (f-g)) := by linear_combination h
  have ea : y ≲ₖ x+y := .of_le hy.le (le_add_of_nonneg_left hx.le)
  kgrow [hr, hf, e, hg, hy, ea]

namespace Pairing

variable {p : Pairing} {primary : Bool}

theorem Uniform.D (h : p.Uniform primary) {i} (hi : i ∈ present primary) (ψ) :
    p.D i ψ = p.D i 0 := by
  rw [Pairing.D, h.freq i hi]; rfl

theorem Uniform.width (h : p.Uniform primary) {i} (hi : i ∈ present primary) (ψ) :
    p.width i ψ = p.width i 0 := by
  rw [Pairing.width, h.D hi]; rfl

namespace Sound

variable (h : p.Sound primary)
include h

theorem D_pos {i} (hi : i ∈ present primary) (ψ) : 0 < p.D i ψ :=
  K.sqrt_pos.mpr (mul_pos h.r_pos (h.freq_pos hi ψ))

theorem width_pos {i} (hi : i ∈ present primary) (ψ) : 0 < p.width i ψ :=
  div_pos h.r_pos (h.D_pos hi ψ)

theorem D_lifts {i} (hi : i ∈ present primary) : Lifts (p.D i) :=
  (LiftsOn.mul (.const _) (h.freq hi).lifts).sqrt

theorem width_lifts {i} (hi : i ∈ present primary) : Lifts (p.width i) :=
  .div (.const _) (h.D_lifts hi) fun _ _ => (h.D_pos hi _).ne'

theorem D_periodic {i} (hi : i ∈ present primary) : PeriodicAngle (p.D i) :=
  (h.freq hi).periodic.post fun x => K.sqrt (p.R * x)

theorem width_periodic {i} (hi : i ∈ present primary) : PeriodicAngle (p.width i) :=
  (h.D_periodic hi).post (p.R / ·)

theorem D_half {i} (hi : i ∈ present primary) (ψ) : p.D i (ψ+K.pi) = p.D i ψ := by
  rw [D, (h.freq hi).half]; rfl

theorem width_half {i} (hi : i ∈ present primary) (ψ) :
    p.width i (ψ+K.pi) = p.width i ψ := by
  rw [width, h.D_half hi]; rfl

theorem width_sq {i} (hi : i ∈ present primary) (ψ) :
    p.width i ψ ^ 2 = p.R / p.f i ψ := by
  have hp := h.r_pos
  have hf := h.freq_pos hi ψ
  rw [width, div_pow, D, K.sq_sqrt (mul_pos hp hf).le]
  field_simp

theorem width_sq_mul {i} (hi : i ∈ present primary) (ψ) :
    p.width i ψ ^ 2 * p.f i ψ = p.R := by
  rw [h.width_sq hi, div_mul_cancel₀ _ (h.freq_pos hi ψ).ne']

theorem width_near {i} (hi : i ∈ active primary) (ψ) :
    p.width i ψ - p.width i 0 ≲ₖ tol * p.width i 0 :=
  have hi' := present_of_active hi
  width_stable (h.width_pos hi' _) (h.width_pos hi' _) (h.freq_pos hi' _)
    ((h.width_sq_mul hi' _).trans (h.width_sq_mul hi' _).symm)
    tol_tiny (h.freq_near hi ψ)

theorem width_same {i} (hi : i ∈ active primary) (ψ) :
    p.width i ψ ≐ₖ p.width i 0 := by
  kgrow [h.width_near hi ψ, tol_tiny]

theorem screen_pos : 0 < p.screen :=
  h.width_pos (present_of_active (broad_active primary)) 0

theorem ratio_pos : 0 < p.ratio :=
  div_pos (h.width_pos (present_of_active (narrow_active primary)) 0) h.screen_pos

theorem ratio_mist : p.ratio ≐ₖ[mist] 1 := by
  kgrow [h.ratio_lo, h.ratio_hi, slip_mist, slipRoot_mist]

theorem ratio_tiny : p.ratio ≺ₖ 1 := by
  kgrow [h.ratio_hi, slipRoot_pow, slipRoot_tiny]

theorem ratio (he : primary = false) : p.ratio ≐ₖ slip := by
  kgrow [h.ratio_unit he, tol_tiny]

theorem narrow_eq : p.width .narrow 0 = p.ratio * p.screen :=
  (div_mul_cancel₀ _ h.screen_pos.ne').symm

theorem width_narrow (ψ) : p.width .narrow ψ ≐ₖ p.ratio * p.screen := by
  rw [← h.narrow_eq]
  exact h.width_same (narrow_active _) _

theorem width_broad (ψ) : p.width .broad ψ ≐ₖ p.screen :=
  h.width_same (broad_active _) _

theorem width_main (b ψ) : p.width (.main b) ψ ≐ₖ[mist] 1 := by
  cases b
  · change p.width .narrow ψ ≐ₖ[mist] 1
    kgrow [h.width_narrow ψ, h.ratio_mist, h.screen]
  · change p.width .broad ψ ≐ₖ[mist] 1
    kgrow [h.width_broad ψ, h.screen]

theorem width_outer_abs (o ψ) (he : primary = false) :
    p.width (.outer o) ψ ≐ₖ halo := by
  kgrow [h.width_outer o ψ he, h.unit he, tol_tiny]

theorem width {i} (hi : i ∈ active primary) (ψ) : p.width i ψ ≐ₖ[haze] 1 := by
  rcases active_cases hi with rfl | rfl | ⟨he, o, rfl⟩
  · exact (h.width_main false ψ).mono mist_le_haze
  · exact (h.width_main true ψ).mono mist_le_haze
  · kgrow [h.width_outer_abs o ψ he, haze_halo, halo_mist]

theorem f {i} (hi : i ∈ active primary) (ψ) : p.f i ψ ≐ₖ[haze] 1 := by
  kgrow [h.width_sq_mul (present_of_active hi) ψ, h.width hi ψ, h.r, mist_le_haze]

theorem D {i} (hi : i ∈ active primary) (ψ) : p.D i ψ ≐ₖ[haze] 1 := by
  unfold Pairing.D
  kgrow [h.f hi ψ, h.freq_pos (present_of_active hi) ψ, h.r_pos, h.r, mist_le_haze]

theorem m_main (b ψ) : p.m (.main b) ψ ≐ₖ 1 := by
  kgrow [h.mass_main b ψ, mu_tiny]

theorem m_bound {i} (hi : i ∈ active primary) (ψ) : p.m i ψ ≲ₖ 1 := by
  rcases active_cases hi with rfl | rfl | ⟨he, o, rfl⟩
  · exact (h.m_main false ψ).1
  · exact (h.m_main true ψ).1
  · kgrow [h.mass_outer o ψ he, mu_tiny]

theorem m {i} (hi : i ∈ active primary) (ψ) : p.m i ψ ≐ₖ[haze] 1 := by
  rcases active_cases hi with rfl | rfl | ⟨he, o, rfl⟩
  · exact (h.m_main false ψ).mono (Ultra.Budget.base_le _)
  · exact (h.m_main true ψ).mono (Ultra.Budget.base_le _)
  · kgrow [h.mass_outer o ψ he, mu_haze]

theorem width_sat (he : primary = false) (ψ) : p.width .sat ψ ≺ₖ[haze] 1 := by
  subst primary
  kgrow [h.sat_lo rfl ψ, h.radius rfl, h.width_sq_mul sat_present ψ]

theorem width_exact {i} (hi : i ∈ active primary) (ψ) : ExactPrice 0 (p.width i ψ) := by
  kgrow [h.width hi ψ]

theorem width_price {i} (hi : i ∈ present primary) (ψ) : Price 0 (p.width i ψ) := by
  rcases present_cases hi with ha | ⟨he, rfl⟩
  · exact (h.width_exact ha ψ).price
  · kgrow [h.width_sat he ψ]

end Sound
end Pairing

theorem Slow.const (x : K) : Slow (fun _ => x) where
  lifts := .const _
  periodic := .const _
  half _ := rfl
  lip := ⟨0, fun _ _ => by rw [sub_self, abs_zero, zero_mul]⟩

theorem Kit.frac_main (k : Kit) (z b) : k.frac z (.main b) = k.mainFrac z b := by
  cases b <;> rfl

theorem Kit.total (k : Kit) (z b) :
    ∑ i ∈ (active false).filter (·.side == b), k.frac z i = 1 := by
  rw [sum_filter_active_false, k.frac_main, frac, frac, mainFrac, mul_add]
  ring

theorem Parameters.Distant.uniform {c : Parameters} {f z}
    (hf : c.kit.Tuned f) (hz : |z| ≤ c.margin) :
    c.Distant (c.kit.uniform f z) where
  radius := rfl
  freq _ := .const _
  tuned _ := hf
  mass _ _ := .const _
  total b := by simp only [Kit.uniform, circleZ_const]; exact c.kit.total z b
  close := ⟨z, hz, fun _ _ _ => by simpa [Kit.uniform] using tol_pos.le⟩

/-! ## Initial data -/

theorem Pairing.Uniform.doublet (R F G) :
    (Pairing.doublet R F G).Uniform true where
  freq _ _ _ := rfl
  mass _ _ _ := rfl

namespace Initial

variable {R F G : K} (h : Initial R F G)
include h

theorem radius_pos : 0 < R := slipRoot_pos.trans_le h.radius.1
theorem narrow_pos : 0 < F := slipRoot_pos.trans_le h.narrow.1
theorem broad_pos : 0 < G :=
  (mul_pos slipRoot_pos (pow_pos slip_pos 2)).trans_le h.broad.1

theorem radius_mist : R ≐ₖ[mist] 1 := by
  kgrow [h.radius.1, h.radius.2, slipRoot_mist, slipRoot_pos]
theorem narrow_mist : F ≐ₖ[mist] 1 := by
  kgrow [h.narrow.1, h.narrow.2, slipRoot_mist, slipRoot_pos]
theorem broad_mist : G ≐ₖ[mist] 1 := by
  kgrow [h.broad.1, h.broad.2, slipRoot_mist, slipRoot_pos, slip_mist]

theorem screen : (Pairing.doublet R F G).screen ≐ₖ[mist] 1 := by
  change R / K.sqrt (R * G) ≐ₖ[mist] 1
  kgrow [h.radius_mist, h.broad_mist, h.radius_pos, h.broad_pos]

theorem ratio : (Pairing.doublet R F G).ratio = K.sqrt (G/F) := by
  have hr := h.radius_pos
  have hf := h.narrow_pos
  have hg := h.broad_pos
  have x := K.sqrt_pos.mpr (mul_pos hr hf)
  have y := K.sqrt_pos.mpr (mul_pos hr hg)
  change (R / K.sqrt (R*F)) / (R / K.sqrt (R*G)) = _
  refine (K.sqrt_eq (by positivity) ?_).symm
  rw [div_pow, div_pow, div_pow, K.sq_sqrt (mul_pos hr hf).le, K.sq_sqrt (mul_pos hr hg).le]
  field_simp

theorem sound : (Pairing.doublet R F G).Sound true where
  r_pos := h.radius_pos
  r := h.radius_mist
  freq _ := .const _
  freq_pos {i} hi _ := by
    have hi' : i = .narrow ∨ i = .broad := by simpa [present, active] using hi
    rcases hi' with rfl | rfl
    · exact h.narrow_pos
    · exact h.broad_pos
  mass _ := .const _
  mass_pos hi _ := by simp [Pairing.doublet, hi]
  total b := by
    rw [sum_filter_active_true]
    simp only [Pairing.doublet, circleZ_const, ite_eq_left (main_active true b)]
  freq_near _ _ := by simp only [Pairing.doublet, sub_self]; exact .zero
  mass_near _ _ := by simp only [Pairing.doublet, sub_self]; exact .zero
  mass_main b _ := by simp [Pairing.doublet, main_active, KBound.zero]
  mass_outer _ _ he := by contradiction
  screen := h.screen
  ratio_lo := by
    rw [h.ratio]
    kgrow [h.narrow.2, h.broad.1, slipRoot_pos, slip_pos, h.narrow_pos]
  ratio_hi := by
    rw [h.ratio]
    kgrow [h.narrow.1, h.broad.2, slipRoot_pos, slip_pos, h.broad_pos]
  ratio_unit he := by contradiction
  width_outer _ _ he := by contradiction
  radius he := by contradiction
  unit he := by contradiction
  sat_lo he := by contradiction
  sat_hi he := by contradiction
  unmod _ := .doublet ..

end Initial

/-! ## Distant data -/

theorem Pairing.Uniform.kit (k : Kit) (f z) : (k.uniform f z).Uniform false where
  freq _ _ _ := rfl
  mass _ _ _ := rfl

namespace Kit.Plain

variable {k : Kit} (h : k.Plain) {z : K}
include h

theorem aim_pos (i : Species) : 0 < k.aim 1 i := by
  cases i with
  | narrow => exact slip_pos
  | broad => exact zero_lt_one
  | outer o => exact mul_pos halo_pos (h.scale_pos _)
  | sat => exact zero_lt_one

theorem freq_pos (i : Species) : 0 < k.freq 1 i := inv_pos.mpr (pow_pos (h.aim_pos i) 2)

omit h in
theorem weight_tiny (hz : z ≺ₖ 1) (o) : k.weight z o - k.b o ≺ₖ 1 := by
  rw [Kit.weight, add_sub_cancel_left]
  split
  · exact hz
  · exact kstrict_zero_iff.mpr one_ne_zero

theorem weight_z_pos (hz : z ≺ₖ 1) (o) : 0 < k.weight z o := by
  kgrow [weight_tiny (k := k) hz o, h.weight_pos o, h.weight o]

theorem weight_z (hz : z ≺ₖ 1) (o) : k.weight z o ≐ₖ 1 := by
  kgrow [weight_tiny (k := k) hz o, h.weight o]

theorem frac_outer (hz : z ≺ₖ 1) (o) : k.frac z (.outer o) ≐ₖ mu := by
  rw [Kit.frac]
  kgrow [h.weight_z hz o]

theorem frac_main (hz : z ≺ₖ 1) (b) : k.frac z (.main b) - 1 ≲ₖ mu := by
  rw [Kit.frac_main, Kit.mainFrac, sub_right_comm, sub_self]
  kgrow [h.weight_z hz (b, false), h.weight_z hz (b, true)]

theorem frac_main_pos (hz : z ≺ₖ 1) (b) : 0 < k.frac z (.main b) := by
  kgrow [h.frac_main hz b, mu_tiny]

theorem frac_pos (hz : z ≺ₖ 1) {i} (hi : i ∈ active false) : 0 < k.frac z i := by
  rcases active_cases hi with rfl | rfl | ⟨_, o, rfl⟩
  · exact h.frac_main_pos hz false
  · exact h.frac_main_pos hz true
  · exact mul_pos mu_pos (h.weight_z_pos hz o)

theorem frac_lower (hz : z ≺ₖ 1) {i} (hi : i ∈ active false) : mu ≲ₖ k.frac z i := by
  have h1 (b) : mu ≲ₖ k.frac z (.main b) := by kgrow [h.frac_main hz b, mu_tiny]
  rcases active_cases hi with rfl | rfl | ⟨_, o, rfl⟩
  · exact h1 false
  · exact h1 true
  · exact (h.frac_outer hz o).2

end Kit.Plain

namespace Kit.Tuned

variable {k : Kit} {f : Species → K} (hf : k.Tuned f)
include hf

theorem near (hk : k.Plain) {i} (hi : i ∈ active false) :
    f i - k.freq 1 i ≲ₖ tol * k.freq 1 i := by
  have hp := hk.freq_pos i
  rw [show f i - k.freq 1 i = (f i / k.freq 1 i - 1) * k.freq 1 i by field_simp]
  kgrow [hf.freq i hi]

theorem pos (hk : k.Plain) (i) : 0 < f i := by
  rcases present_cases (present_false i) with ha | ⟨_, rfl⟩
  · kgrow [hf.near hk ha, hk.freq_pos i, tol_tiny]
  · exact (pow_pos K.logSize_pos _).trans_le hf.sat_lo

end Kit.Tuned

namespace Parameters.Distant

variable {c : Parameters} {p : Pairing} (h : c.Distant p) (hc : c.Fits)
include h hc

theorem freq_pos (i ψ) : 0 < p.f i ψ := (h.tuned ψ).pos hc.kit i

theorem freq_aim {i} (hi : i ∈ active false) (ψ) :
    p.f i ψ - c.kit.freq 1 i ≲ₖ tol * c.kit.freq 1 i :=
  (h.tuned ψ).near hc.kit hi

theorem freq_near {i} (hi : i ∈ active false) (ψ) :
    p.f i ψ - p.f i 0 ≲ₖ tol * p.f i 0 := by
  rw [← sub_sub_sub_cancel_right (p.f i ψ) (p.f i 0) (c.kit.freq 1 i)]
  kgrow [h.freq_aim hc hi ψ, h.freq_aim hc hi 0, tol_tiny]

private theorem approx : ∃ z, z ≺ₖ 1 ∧
    ∀ i ∈ active false, ∀ ψ, p.m i ψ - c.kit.frac z i ≲ₖ tol := by
  obtain ⟨z, hz, ha⟩ := h.close
  exact ⟨z, by kgrow [hz, hc.margin], fun i hi ψ => by kgrow [ha i hi ψ]⟩

theorem mass_pos {i} (hi : i ∈ active false) (ψ) : 0 < p.m i ψ := by
  obtain ⟨z, hz, ha⟩ := h.approx hc
  kgrow [ha i hi ψ, hc.kit.frac_pos hz hi, hc.kit.frac_lower hz hi, tol_mu]

theorem mass_near {i} (hi : i ∈ active false) (ψ) : p.m i ψ - p.m i 0 ≲ₖ tol := by
  obtain ⟨z, _, ha⟩ := h.approx hc
  rw [← sub_sub_sub_cancel_right (p.m i ψ) (p.m i 0) (c.kit.frac z i)]
  kgrow [ha i hi ψ, ha i hi 0]

theorem mass_main (b ψ) : p.m (.main b) ψ - 1 ≲ₖ mu := by
  obtain ⟨z, hz, ha⟩ := h.approx hc
  rw [← sub_add_sub_cancel (p.m (.main b) ψ) (c.kit.frac z (.main b)) 1]
  kgrow [ha _ (main_active false b) ψ, hc.kit.frac_main hz b, tol_mu]

theorem mass_outer (o ψ) : p.m (.outer o) ψ ≐ₖ mu := by
  obtain ⟨z, hz, ha⟩ := h.approx hc
  kgrow [ha _ (outer_active o) ψ, hc.kit.frac_outer hz o, tol_mu]

theorem width_aim {i} (hi : i ∈ active false) (ψ) :
    p.width i ψ - c.kit.aim 1 i ≲ₖ tol * c.kit.aim 1 i := by
  have hp := h.freq_pos hc i ψ
  have hw : 0 < p.width i ψ := by
    rw [Pairing.width, Pairing.D, h.radius, one_mul]
    exact div_pos zero_lt_one (K.sqrt_pos.mpr hp)
  refine width_stable hw (hc.kit.aim_pos i) (hc.kit.freq_pos i) ?_ tol_tiny (h.freq_aim hc hi ψ)
  rw [Pairing.width, Pairing.D, h.radius, one_mul, div_pow, K.sq_sqrt hp.le, Kit.freq]
  have := hc.kit.aim_pos i
  field_simp

theorem unit : p.screen - 1 ≲ₖ tol := by
  simpa only [Pairing.screen, Kit.aim, mul_one] using h.width_aim hc (broad_active _) 0

theorem ratio_unit : p.ratio - slip ≲ₖ tol * slip := by
  have hn : p.width .narrow 0 - slip ≲ₖ tol * slip := h.width_aim hc (narrow_active _) 0
  have hs : p.screen ≐ₖ 1 := by kgrow [h.unit hc, tol_tiny]
  have hs' : p.screen ≠ 0 := by kgrow [hs]
  rw [show p.ratio - slip =
      ((p.width .narrow 0 - slip) - (p.screen - 1) * slip) / p.screen by
    rw [Pairing.ratio]; field_simp; ring]
  kgrow [hn, hs, h.unit hc]

theorem width_outer (o ψ) : p.width (.outer o) ψ / p.screen ≐ₖ halo := by
  have ho : p.width (.outer o) ψ - halo * c.kit.α o ≲ₖ tol * (halo * c.kit.α o) :=
    h.width_aim hc (outer_active o) ψ
  kgrow [ho, h.unit hc, hc.kit.scale o, tol_tiny]

theorem sound : p.Sound false where
  r_pos := h.radius ▸ zero_lt_one
  r := by rw [h.radius]
  freq _ := h.freq _
  freq_pos _ := h.freq_pos hc _
  mass := h.mass _
  mass_pos := h.mass_pos hc
  total := h.total
  freq_near := h.freq_near hc
  mass_near := h.mass_near hc
  mass_main := h.mass_main hc
  mass_outer o ψ _ := h.mass_outer hc o ψ
  screen := by kgrow [h.unit hc, tol_tiny]
  ratio_lo := by kgrow [h.ratio_unit hc, tol_tiny, slipRoot_tiny]
  ratio_hi := by kgrow [h.ratio_unit hc, tol_tiny, slipRoot_tiny, slipRoot_pos]
  ratio_unit _ := h.ratio_unit hc
  width_outer o ψ _ := h.width_outer hc o ψ
  radius _ := h.radius
  unit _ := h.unit hc
  sat_lo _ ψ := (h.tuned ψ).sat_lo
  sat_hi _ ψ := (h.tuned ψ).sat_hi
  unmod he := by contradiction

end Parameters.Distant

theorem Allowed.sound {c primary p} (h : Allowed c primary p) (hc : c.Fits) :
    p.Sound primary := by
  cases primary
  · exact Parameters.Distant.sound h hc
  · obtain ⟨R, F, G, rfl, hi⟩ := h
    exact hi.sound

/-- Soundness at uniform data, even before an exact tuning interval is fixed. -/
theorem Kit.Plain.sound {k : Kit} (h : k.Plain) {f z} (hf : k.Tuned f) (hz : z ≺ₖ 1) :
    (k.uniform f z).Sound false := by
  let c : Parameters := ⟨k, |z|, 1⟩
  have hm : |z| ≺ₖ 1 := by kgrow [hz]
  exact (Parameters.Distant.uniform (c := c) hf le_rfl).sound ⟨h, hm⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart
