module

public import OAI.NumberTheory.Beal.Sensor.PowerSensors
public import OAI.NumberTheory.Beal.PowerPrice.Torus

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Real Finset
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N) [Finite X]

/-- Log radius of all noises in a slot. -/
@[expose] public def rad (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) : ℝ :=
  log (prob (P.base i) j)/2 - (P.win i).rms - log ‖σ (P.win i).d‖

@[expose] public def radius (σ : K →+* ℂ) (i : D) (t : P.Term i) : ℝ :=
  P.rad σ i t.1 + if t.2.isSome then 0 else (P.win i).tau

private def partsBound (c : Cut) : ℝ := if c.J = c.I then 1 else 3

private lemma parts_le (c : Cut) : (c.parts.card : ℝ) ≤ partsBound c := by
  unfold partsBound
  split
  · simp [c.parts_self ‹_›]
  · exact_mod_cast c.card_parts_le_three

local instance : Fintype X := Fintype.ofFinite X

private def moment (w : Win K A) (σ : K →+* ℂ) :=
  𝔼 x, ‖σ ((w.x x : K) / w.d)‖ ^ 2

private def mass (w : Win K A) (σ : K →+* ℂ) :=
  (partsBound w.cut + exp (2*w.tau) * moment w σ) / exp (2*w.rms)

private lemma mean_mass (w : Win K A) : 𝔼 σ, mass w σ = 1 := by
  unfold mass
  simp_rw [div_eq_mul_inv]
  rw [← expect_mul, expect_add_distrib, Fintype.expect_const, ← mul_expect]
  let E := partsBound w.cut + exp (2*w.tau) * (𝔼 σ, moment w σ)
  have h : 0 < E := add_pos_of_pos_of_nonneg
    (by unfold partsBound; split <;> norm_num)
    (mul_nonneg (exp_pos _).le
      (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _))
  change E * (exp (2 * (log E / 2)))⁻¹ = 1
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), exp_log h, mul_inv_cancel₀ h.ne']

omit [Finite X] [NumberField K] in
private lemma d_ne (σ : K →+* ℂ) (i : D) : σ (P.win i).d ≠ 0 :=
  (map_ne_zero σ).mpr (fun h => (P.win i).ne (NumberField.RingOfIntegers.ext h))

private lemma rad_norm (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) :
    exp (2*P.rad σ i j) * ‖σ (P.win i).d‖^2 =
      prob (P.base i) j / exp (2*(P.win i).rms) := by
  have hd := norm_pos_iff.mpr (d_ne P σ i)
  rw [rad, mul_sub, mul_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    exp_sub, exp_sub, exp_log (prob_pos _ _), two_mul (log _), exp_add, ← sq, exp_log hd,
    div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')]

variable [Nonempty X] [Fintype J] [Fintype D] {b : ℝ} [Fintype (P.Assign b)]

omit [NumberField K] in
private lemma marginal (s : J) (f : X → ℝ) : (𝔼 x : P.Assign b, f (x.1 s)) = 𝔼 x, f x := by
  let Y : Type := (({ j // j ≠ s } → X) × (P.Noise → Seed b))
  let e : P.Assign b ≃ X × Y :=
    (Equiv.prodCongr (Equiv.piSplitAt s (fun _ => X)) (Equiv.refl _)).trans
      (Equiv.prodAssoc ..)
  let : Fintype Y := Fintype.ofFinite _
  refine (Fintype.expect_equiv e _ (fun p => f p.1) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ, expect_product]
  simp

omit [NumberField K] in
private lemma carrier_second (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) :
    (𝔼 x : P.Assign b, ‖σ (P.carrier true i j x.1)‖^2) ≤
      ‖σ (P.win i).d‖^2 * moment (P.win i) σ := by
  cases j using Fin.lastCases with
  | last =>
    refine le_trans (b := 0) (by simp [carrier]) (mul_nonneg (sq_nonneg _) ?_)
    exact expect_nonneg fun _ _ => sq_nonneg _
  | cast k =>
    simp only [carrier, ↓reduceIte, Fin.lastCases_castSucc]
    rw [marginal P _ (fun x => ‖σ ((P.win i).x x)‖^2), moment, mul_expect]
    apply expect_le_expect
    intro x _
    rw [map_div₀, norm_div, div_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (d_ne P σ i)))]

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable (e : K →+* F)

private lemma slot (σ : F →+* ℂ) (i : D) (j : Fin (N+1)) :
    ∑ o, exp (2*P.radius (σ.comp e) i (j,o)) *
      (𝔼 x, ‖σ (P.coefficient e true b i (j,o) x)‖^2) ≤
        prob (P.base i) j * mass (P.win i) (σ.comp e) := by
  let τ := σ.comp e
  let w := P.win i
  let d := ‖τ w.d‖
  let r := exp (2*P.rad τ i j)
  let s := exp (2*(P.rad τ i j + w.tau))
  rw [Fintype.sum_option]
  refine le_trans (b := s * (d^2 * moment w τ) + partsBound w.cut * (r * d^2))
    (add_le_add (mul_le_mul_of_nonneg_left (carrier_second P τ i j) (exp_pos _).le) ?_) ?_
  · refine le_trans (b := ∑ _o : P.Piece i, r * d^2) (sum_le_sum ?_) ?_
    · intro o _
      simp [coefficient, radius, r, d, w, τ]
    · rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (parts_le _) (by unfold r; positivity)
  · have hs : s = r * exp (2*w.tau) := by rw [← exp_add, ← mul_add]
    have hr : r * d^2 = prob (P.base i) j / exp (2*w.rms) := rad_norm P τ i j
    change _ ≤ prob (P.base i) j * mass w τ
    apply le_of_eq
    rw [hs, mass, ← mul_div_assoc, mul_div_right_comm, ← hr]
    ring

public lemma rms_rig (h T : ℝ) :
    (P.rig e h T true b).RMS e P.radius := by
  refine ⟨fun σ i => mass (P.win i) σ, ?_, fun i => (mean_mass _).le⟩
  intro σ i
  rw [Fintype.sum_prod_type]
  exact (sum_le_sum fun j _ => slot P e σ i j).trans_eq (by rw [← sum_mul, sum_prob, one_mul])

end OAI.NumberTheory.Beal.WindowPrice.Mux
