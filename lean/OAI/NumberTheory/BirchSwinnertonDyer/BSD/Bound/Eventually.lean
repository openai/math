module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Asymptotic consequences of polynomial bounds
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Bound

variable {I : Type*} {u f : I → ℝ} {l : Filter I}

theorem tendsto_ell_atTop : Tendsto ell atTop atTop :=
  Real.tendsto_log_atTop.comp <| tendsto_atTop_mono (f := id)
    (fun x => (le_abs_self x).trans (le_add_of_nonneg_left zero_le_one)) tendsto_id

namespace Poly

/-- Eventual bound by a power. -/
theorem eventually_lt_pow (h : Poly u f) (hu : Tendsto u l atTop) :
    ∃ k : ℕ, ∀ᶠ i in l, |f i| < u i ^ k := by
  rcases h with ⟨P, hP⟩
  rcases P.power with ⟨n, hn⟩
  use 2 * n + 1
  filter_upwards [hu.eventually (eventually_ge_atTop 2)] with i hi
  have hpos : 0 < u i := by linarith
  calc
    _ ≤ P (u i) := by simpa [abs_of_pos hpos] using hP i
    _ ≤ (2 + u i) ^ n := hn _ hpos.le
    _ ≤ u i ^ (2 * n) := by
      rw [pow_mul]
      gcongr
      nlinarith
    _ < _ := pow_lt_pow_right₀ (by linarith) (Nat.lt_succ_self _)

theorem eventually_lt_exp (h : Poly u f) (hu : Tendsto u l atTop) :
    ∀ᶠ i in l, |f i| < Real.exp (u i) := by
  obtain ⟨k, hk⟩ := h.eventually_lt_pow hu
  filter_upwards [hk, hu.eventually (Real.isLittleO_pow_exp_atTop (n := k) |>.bound zero_lt_one)]
    with i hi h'
  apply hi.trans_le
  apply (le_abs_self _).trans
  simpa [Real.norm_eq_abs, abs_of_pos] using h'

theorem eventually_lt_exp_mul (h : Poly u f) (hu : Tendsto u l atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, |f i| < Real.exp (ε * u i) := by
  apply eventually_lt_exp _ (hu.const_mul_atTop hε)
  refine h.mono ?_
  exact ((refl (fun i => ε * u i)).div_const ε).congr <| fun i =>
    mul_div_cancel_left₀ _ hε.ne'

/-- Polylogarithmic is sublinear. -/
theorem eventually_lt_mul (h : Poly (fun i => ell (u i)) f) (hu : Tendsto u l atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, |f i| < ε * u i := by
  have h' := ((h.abs.div_const ε).add (const _ 1)).eventually_lt_exp
    (tendsto_ell_atTop.comp hu)
  filter_upwards [h', hu.eventually (eventually_ge_atTop 0)] with i hi hui
  rw [exp_ell, abs_of_nonneg hui] at hi
  rw [mul_comm, ← div_lt_iff₀ hε]
  linarith [lt_of_abs_lt hi]

theorem eventually_lt_sqrt (h : Poly (fun i => ell (u i)) f)
    (hu : Tendsto u l atTop) :
    ∀ᶠ i in l, |f i| < Real.sqrt (u i) := by
  filter_upwards [(h.abs.pow 2).eventually_lt_mul hu zero_lt_one] with i hi
  rw [one_mul] at hi
  exact Real.lt_sqrt_of_sq_lt (lt_of_abs_lt hi)

end BSD.Bound.Poly

end OAI.NumberTheory.BirchSwinnertonDyer
