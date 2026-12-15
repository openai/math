module

public import OAI.NumberTheory.Beal.Cyclic.DegreeTwelveBound

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

open Real Shape

private theorem bits (hg : Global Shape.Local) {T N Q k : ℕ}
    (h : PrimitiveSum T N Q) (fT : Full 3 T) (fN : Full 4 N) (fQ : Full 4 Q)
    (r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s)
    (ht : ((max T (max N Q) : ℕ) : ℝ) ≤ r * T)
    (hn : (N : ℝ) ≤ s^2 * ((max T (max N Q) : ℕ) : ℝ))
    (hk : 60 ≤ k * log 2)
    (hc : 4.39 + 0.2001 * log r + log (s + 1) / 3 < (0.2001 - 1/6) * (k * log 2)) :
    max T (max N Q) < 2^k := by
  by_contra! hm
  let M : ℝ := (max T (max N Q) : ℕ)
  have ht' := h.a_pos
  have hn' := h.b_pos
  have hp : 0 < M := by unfold M; positivity
  have ge : k * log 2 ≤ log M := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by unfold M; exact_mod_cast hm)
  have bd := via_global hg h fT fN fQ (hk.trans ge)
  have hi : sqrt N + sqrt Q ≤ (s + 1) * sqrt M := by
    have hh := sqrt_le_sqrt hn
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs] at hh
    rw [add_mul, one_mul]
    exact add_le_add hh (sqrt_le_sqrt (by unfold M; exact_mod_cast show Q ≤ max T (max N Q) by omega))
  have h₁ := log_le_log (by positivity) hi
  have h₂ := log_le_log hp ht
  rw [log_mul (by positivity) (by positivity), log_sqrt hp.le] at h₁
  rw [log_mul hr.ne' (by positivity)] at h₂
  linarith

end OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

namespace OAI.NumberTheory.Beal.Cyclic

theorem degreeTwelve_of_global (hg : Global Shape.Local) : DegreeTwelve where
  bound := DegreeTwelve.via_global hg
  lt {T N Q} h fT fN fQ ht := by
    refine DegreeTwelve.bits hg h fT fN fQ 2 1 (by norm_num) (by norm_num) ?_ ?_
      (by push_cast; beal_num) (by push_cast; beal_num)
    · exact_mod_cast show max T (max N Q) ≤ 2*T by omega
    · rw [one_pow, one_mul]
      exact_mod_cast show N ≤ max T (max N Q) by omega
  sharp {T N Q} h fT fN fQ hn := by
    refine DegreeTwelve.bits hg h fT fN fQ (256/255) (1/16) (by norm_num) (by norm_num) ?_ ?_
      (by push_cast; beal_num) (by push_cast; beal_num)
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      have := h.c_le
      exact_mod_cast show max T (max N Q) * 255 ≤ 256*T by omega
    · rw [show ((1:ℝ)/16)^2 = 1/256 by norm_num, one_div, le_inv_mul_iff₀ (by norm_num)]
      exact_mod_cast show 256*N ≤ max T (max N Q) by omega

end OAI.NumberTheory.Beal.Cyclic
