module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reading
import OAI.NumberTheory.Langlands.PlacesRational
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Correcting the mean radius

Guards the step of using nonnegative mean radii when only a second moment estimate
is known.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Real _root_.NumberField

section

variable {ι κ : Type*}

lemma favg_equiv [Finite ι] [Finite κ] (e : ι ≃ κ) (f : κ → ℝ) :
    favg (fun i => f (e i)) = favg f := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [favg_eq, favg_eq, Fintype.card_congr e, e.sum_comp]

lemma favg_comm [Finite ι] [Finite κ] (f : ι → κ → ℝ) :
    favg (fun i => favg (f i)) = favg (fun j => favg (fun i => f i j)) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  simp only [favg_eq, ← Finset.sum_div]
  rw [Finset.sum_comm, div_right_comm]

/-- Bound on the expected maximum over an activating pair. -/
private lemma favg_pair [Finite ι] [Nonempty ι] (e : ι ≃ ι) (f : ι → ℝ)
    (h : favg (fun i => f i ^ 2) ≤ 1) :
    favg (fun i => max (f i) (f (e i))) ≤ √2 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * √2)
  rw [← favg_mul]
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  calc
    _ ≤ favg (fun i => 2 + f i ^ 2 + f (e i) ^ 2) := by
      apply favg_mono
      intro i
      rcases le_total (f i) (f (e i)) with hi|hi
      · rw [max_eq_right hi]
        nlinarith [sq_nonneg (√2 - f (e i))]
      · rw [max_eq_left hi]
        nlinarith [sq_nonneg (√2 - f i)]
    _ ≤ _ := by
      rw [favg_add, favg_add, favg_const, favg_equiv e (fun i => f i ^ 2)]
      linarith

end

lemma integer_product {K : Type} [Field K] [NumberField K] {x : 𝓞 K} (hx : x ≠ 0) :
    0 ≤ favg (fun σ : K →+* ℂ => log ‖σ x‖) := by
  classical
  rw [favg_eq]
  refine div_nonneg ?_ (by positivity)
  have hK : (x : K) ≠ 0 := by exact_mod_cast hx
  rw [← Real.log_prod (fun σ _ => norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr hK))]
  apply Real.log_nonneg
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun σ : K →+* ℂ => ‖σ x‖)
    (fun σ => ‖σ x‖) (fun σ => by simp [RingHom.equivRatAlgHom_apply])]
  rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings, ← Algebra.coe_norm_int]
  rw [map_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)

namespace Reading

variable (r : Reading) (D : (r.F →+* ℂ) → ℝ)

lemma Y_nonneg (σ x) : 0 ≤ r.Y D σ x := posLog_nonneg

lemma norm_le_exp (σ x) : ‖σ (r.y x)‖ ≤ exp (D σ + r.Y D σ x) := by
  rcases (norm_nonneg (σ (r.y x))).eq_or_lt with h|h
  · exact h ▸ (exp_pos _).le
  have hz : log (‖σ (r.y x)‖ * exp (-D σ)) ≤ posLog (‖σ (r.y x)‖ * exp (-D σ)) :=
    le_max_right ..
  rw [log_mul h.ne' (exp_pos _).ne', log_exp] at hz
  rw [←log_le_iff_le_exp h]
  unfold Y
  linarith

lemma correct (h : r.Moment D) : -(log 2 + √2) ≤ favg D := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (FinPlace r.F))
  obtain ⟨f, hf, hfm⟩ := r.active v
  let δ (x : r.lab) := r.y x - r.y (f x)
  have hδ (x) : δ x ≠ 0 := fun h => hfm x (show δ x ∈ v.asIdeal from h ▸ Ideal.zero_mem _)
  suffices 0 ≤ favg D + log 2 + √2 by linarith
  calc
    0 ≤ favg (fun x => favg (fun σ : r.F →+* ℂ => log ‖σ (δ x)‖)) :=
      favg_nonneg fun x => integer_product (hδ x)
    _ ≤ favg (fun σ => D σ + log 2 + √2) := by
      rw [favg_comm (fun x (σ : r.F →+* ℂ) => log ‖σ (δ x)‖)]
      apply favg_mono
      intro σ
      calc
        _ ≤ favg (fun x => (D σ + log 2) + max (r.Y D σ x) (r.Y D σ (f x))) := by
          apply favg_mono
          intro x
          have hn : 0 < ‖σ (δ x)‖ := by
            rw [norm_pos_iff, map_ne_zero]
            exact_mod_cast hδ x
          rw [log_le_iff_le_exp hn, add_comm (D σ), add_assoc,
            exp_add, exp_log (by norm_num : (0:ℝ)<2), two_mul]
          rw [show σ (δ x) = σ (r.y x) - σ (r.y (f x)) from map_sub σ _ _]
          refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
          · exact (r.norm_le_exp ..).trans (exp_le_exp.mpr (by gcongr; apply le_max_left))
          · exact (r.norm_le_exp ..).trans (exp_le_exp.mpr (by gcongr; apply le_max_right))
        _ ≤ _ := by
          rw [favg_add, favg_const]
          gcongr
          exact favg_pair ⟨f, f, hf, hf⟩ (r.Y D σ) (h σ)
    _ = _ := by rw [favg_add, favg_add, favg_const, favg_const]

lemma correct_three (h : r.Moment D) : -3 ≤ favg D := by
  apply le_trans _ (r.correct D h)
  have : log 2 ≤ 1 := (log_le_iff_le_exp (by norm_num)).mpr (by
    linarith [add_one_le_exp (1 : ℝ)])
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end Reading
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

/-!
# Narrow bills

We use the same identity gauge as in `realization:T:cost`. To estimate the dual
cost directly, put b proportional to Y². Against an exponential test at z, the
tail charge z(Y-T)₊ only beats b at large z; there we use a quadratic inequality
and absorb into c² exp(z/2).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Real MeasureTheory

namespace NarrowProof

def L (c : ℝ) : ℝ := 1 + log (1/c)

lemma L_eq {c : ℝ} (hc : 0 < c) : L c = log (exp 1 / c) := by
  rw [L, one_div, log_inv, log_div (exp_pos _).ne' hc.ne', log_exp]
  ring

lemma one_le_L {c : ℝ} (hc : 0 < c) (h1 : c ≤ 1) : 1 ≤ L c :=
  le_add_of_nonneg_right <| log_nonneg <| (one_le_div hc).mpr h1

lemma quadratic {c z : ℝ} (hc : 0 < c) (hL : 1 ≤ L c) (hz : 16 * L c ≤ z) :
    z^2 ≤ 64 * L c * c^4 * exp (z/2) := by
  have hk : 0 ≤ z := by linarith
  have hex : (1/c)^4 ≤ exp (z/4) := by
    rw [← log_le_iff_le_exp (by positivity), log_pow]
    dsimp [L] at hz
    push_cast
    linarith
  rw [one_div, inv_pow, ← one_div, div_le_iff₀ (by positivity)] at hex
  calc
    _ ≤ (8 * exp (z/8))^2 := by
      gcongr
      linarith [add_one_le_exp (z/8)]
    _ ≤ (8 * exp (z/8))^2 * (L c * (exp (z/4) * c^4)) :=
      le_mul_of_one_le_right (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hL hex)
    _ = _ := by
      rw [show z/2 = z/8 + z/8 + z/4 by ring, exp_add, exp_add]
      ring

lemma tail {c z y T : ℝ} (hc : 0 < c) (hL : 1 ≤ L c) (hz : 0 ≤ z)
    (hy : 0 ≤ y) (ht : 0 ≤ T) (h : y ≤ T ∨ T = 1/c^2) :
    z * max 0 (y - T) ≤ 16 * L c * c^2 * y^2 + c^2 * exp (z/2) := by
  have hL' : 0 < L c := by linarith
  by_cases hyt : y ≤ T
  · rw [max_eq_left (sub_nonpos.mpr hyt), mul_zero]
    positivity
  have hgt := lt_of_not_ge hyt
  refine le_trans (mul_le_mul_of_nonneg_left (max_le hy (sub_le_self y ht)) hz) ?_
  rcases le_total z (16 * L c) with hs|hb
  · rw [h.resolve_left hyt, div_lt_iff₀ (by positivity)] at hgt
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      _ ≤ 16 * L c * y * (y*c^2) :=
        (mul_le_mul_of_nonneg_right hs hy).trans
          (le_mul_of_one_le_right (by positivity) hgt.le)
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < 64 * L c * c^2)
    linarith only [quadratic hc hL hb, sq_nonneg (z - 32 * L c * c^2 * y)]

def H (c T y : ℝ) := 6*c^2 + max 0 (y - T)
def B (c y : ℝ) := 16 * L c * c^2 * y^2

lemma charge {ι : Type} [Nonempty ι] {Y : ι → ℝ} {c T : ℝ}
    (hc : 0 < c) (hL : 1 ≤ L c)
    (hy : ∀ i, 0 ≤ Y i) (ht : 0 ≤ T) (h : ∀ i, Y i ≤ T ∨ T = 1/c^2) :
    Psi.charge (fun i => H c T (Y i)) (fun i => B c (Y i)) ≤ 26 * c^2 := by
  have hn : (-(1/2):ℝ) < 0 := by norm_num
  calc
    _ ≤ ∫ z in Set.Ioi 0, (13 * c^2) * exp (-(1/2) * z) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun z =>
        mul_nonneg (exp_pos _).le (Psi.env_nonneg ..))
        ((integrableOn_exp_mul_Ioi hn 0).integrable.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz' := (Set.mem_Ioi.mp hz).le
      rw [show -(1/2) * z = z/2 + -z by ring, exp_add, ← mul_assoc, mul_comm _ (exp (-z))]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply Psi.env_le (by positivity)
      intro i
      have hz'' : z ≤ 2 * exp (z/2) := by linarith [add_one_le_exp (z/2)]
      dsimp [H, B]
      linarith only [tail hc hL hz' (hy i) ht (h i),
        mul_le_mul_of_nonneg_left hz'' (sq_nonneg c)]
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi hn, mul_zero, exp_zero]
      ring

lemma disk {c T d y : ℝ} (hc : 0 < c) (hL : 1 ≤ L c) :
    (1 + 5*c^2) * exp (d + (3*L c + T)) + exp (d + y) ≤
      exp (d + (3*L c + T) + H c T y) := by
  let e := d + (3*L c + T)
  let z := max 0 (y - T)
  have he : e ≤ e + z := le_add_of_nonneg_right (le_max_left ..)
  have hz : y - T ≤ z := le_max_right ..
  have hy : exp (d + y) ≤ c^2 * exp (e + z) := by
    rw [← log_le_log_iff (exp_pos _) (by positivity),
      log_exp, log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp]
    push_cast
    dsimp [e]
    simp only [L, one_div, log_inv] at hL ⊢
    linarith
  calc
    _ ≤ (1 + 5*c^2) * exp (e + z) + c^2 * exp (e + z) := add_le_add
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity)) hy
    _ = (6 * c^2 + 1) * exp (e + z) := by ring
    _ ≤ exp (6 * c^2) * exp (e + z) :=
      mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity)
    _ = _ := by rw [← exp_add]; congr 1; dsimp [e,z,H]; ring

variable {r : Reading} {D : (r.F →+* ℂ) → ℝ}

lemma bill (hD : r.Moment D) (c T : ℝ) (lo : r.tau ≤ c) (hi : c ≤ 1 / 2)
    (ht : 0 ≤ T) (h : ∀ σ x, r.Y D σ x ≤ T ∨ T = 1/c^2) :
    ∃ b ∈ r.budget, b ≤ r.nu * favg D + (55 * L c * c + r.tau * T) / r.a := by
  have hc := r.tau_pos.trans_le lo
  have hL := one_le_L hc (by linarith)
  have hL' : 0 < L c := by linarith
  let g := Gauge.unit r c lo hi (fun σ => D σ + (3*L c + T))
    (by rw [favg_add, favg_const]; linarith [r.correct_three D hD])
    (fun σ x => H c T (r.Y D σ x)) (fun σ x => B c (r.Y D σ x))
    (fun _ _ => by unfold H; positivity)
    (fun _ _ => by unfold B; positivity)
    (fun σ x => (add_le_add_right (r.norm_le_exp D σ x) _).trans (disk hc hL))
  have hp : g.penalty ≤ 42 * L c * c^2 := by
    apply favg_le
    intro σ
    have hav : favg (g.b σ) ≤ 16 * L c * c^2 := by
      change favg (fun x => 16 * L c * c^2 * (r.Y D σ x)^2) ≤ _
      rw [favg_mul]
      exact mul_le_of_le_one_right (by positivity) (hD σ)
    have hch : Psi.charge (g.H σ) (g.b σ) ≤ 26 * c^2 :=
      charge hc hL (r.Y_nonneg D σ) ht (h σ)
    linarith [mul_le_mul_of_nonneg_right hL (sq_nonneg c)]
  refine ⟨g.bill, ⟨g, rfl⟩, ?_⟩
  rw [r.nu_eq, div_mul_eq_mul_div, ← add_div]
  apply div_le_div_of_nonneg_right _ r.a_pos.le
  have hp' : g.penalty / g.c ≤ 42 * L c * c := by
    change g.penalty / c ≤ _
    rw [div_le_iff₀ hc]
    exact hp.trans_eq (by ring)
  have hav : favg g.D = favg D + (3*L c + T) := by
    change favg (fun σ => D σ + _) = _
    rw [favg_add, favg_const]
  rw [hav, show g.c = c from rfl, show log (1 / c) = L c - 1 by unfold L; ring]
  change g.penalty / c ≤ _ at hp'
  linarith [mul_le_mul_of_nonneg_right lo hL'.le]

/-- Optimizing scale. -/
lemma optimize {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/2) :
    ∃ c, τ ≤ c ∧ c ≤ 1/2 ∧
      55 * L c * c + τ * (1/c^2) ≤ 100 * τ^(1/3 : ℝ) * L τ^(2/3 : ℝ) := by
  have h1 := hτ'.trans (by norm_num : (1/2:ℝ) ≤ 1)
  have hl := one_le_L hτ h1
  have hl' : 0 < L τ := by linarith
  let q := (τ / L τ) ^ (1/3 : ℝ)
  have hq : 0 < q := by unfold q; positivity
  have hq3 : q^3 = τ / L τ := by
    rw [show q = _ from rfl, ← rpow_mul_natCast (by positivity)]
    norm_num
  have hq1 : q ≤ 1 := by
    by_contra! h
    have : q^3 ≤ 1 := by rw [hq3]; exact (div_le_one hl').mpr (h1.trans hl)
    exact not_lt.mpr this (one_lt_pow₀ h (by decide))
  have hqτ : τ ≤ q := by
    have hlog : L τ ≤ 1 / τ := by
      unfold L
      linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 / τ)]
    by_contra! h
    have h3 := pow_lt_pow_left₀ h hq.le (by decide : 3 ≠ 0)
    rw [hq3, div_lt_iff₀ hl'] at h3
    rw [le_div_iff₀ hτ] at hlog
    linarith [mul_le_mul_of_nonneg_right hlog (sq_nonneg τ),
      mul_le_mul_of_nonneg_left h1 hτ.le]
  let c := min q (1 / 2)
  have lo : τ ≤ c := le_min hqτ hτ'
  have hc := hτ.trans_le lo
  have cq : c ≤ q := min_le_left ..
  have hLc : L c ≤ L τ :=
    add_le_add_right (log_le_log (by positivity) (one_div_le_one_div_of_le hτ lo)) _
  have qc : q ≤ 2 * c := by
    have : q/2 ≤ c := le_min (by linarith) (by linarith)
    linarith
  have hT : τ * (1/c^2) ≤ 4 * L τ * q := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    calc
      _ = q^3 * L τ := (eq_div_iff hl'.ne').mp hq3 |>.symm
      _ = q^2 * q * L τ := by ring
      _ ≤ (2*c)^2 * q * L τ := by gcongr
      _ = _ := by ring
  refine ⟨c, lo, min_le_right .., ?_⟩
  calc
    _ ≤ 55 * L τ * q + 4 * L τ * q := add_le_add (by gcongr) hT
    _ ≤ 100 * L τ * q := by nlinarith
    _ = _ := by
      unfold q
      rw [div_rpow hτ.le hl'.le, mul_div_assoc', div_eq_iff (by positivity), mul_assoc
        (100 * _), ← rpow_add hl']
      norm_num
      ring

theorem bounds : Narrow where
  coarse r D hD := by
    obtain ⟨b, hb, hu⟩ := bill hD (1/2) _ r.tau_le_half le_rfl
      (by positivity) (fun _ _ => .inr rfl)
    refine ⟨b, hb, hu.trans (add_le_add_right
      (div_le_div_of_nonneg_right ?_ r.a_pos.le) _)⟩
    unfold L
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/(1/2)), r.tau_le_half]
  narrow r D hD := by
    obtain ⟨c, lo, hi, h⟩ := optimize r.tau_pos r.tau_le_half
    obtain ⟨b, hb, hu⟩ := bill hD c _ lo hi (by positivity) (fun _ _ => .inr rfl)
    refine ⟨b, hb, hu.trans ?_⟩
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← L_eq r.tau_pos]
    exact add_le_add_right (div_le_div_of_nonneg_right h r.a_pos.le) _
  narrow_exact r D h := by
    have hD : r.Moment D := by intro σ; simp [h]
    obtain ⟨b, hb, hu⟩ := bill hD r.tau 0 le_rfl r.tau_le_half
      le_rfl (fun σ x => .inl (h σ x).le)
    refine ⟨b, hb, hu.trans ?_⟩
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← L_eq r.tau_pos]
    refine add_le_add_right (div_le_div_of_nonneg_right ?_ r.a_pos.le) _
    have hL := one_le_L r.tau_pos (r.tau_le_half.trans (by norm_num))
    nlinarith [r.tau_pos]

end NarrowProof
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
