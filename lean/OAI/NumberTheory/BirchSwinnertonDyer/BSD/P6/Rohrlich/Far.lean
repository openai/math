module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich.Vane

/-! Estimate moving from truncation height toward cusp. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich

open BSD.Modular Function.Periodic
open scoped UpperHalfPlane Real

variable {N : ℕ} [NeZero N] {F : ℍ → ℂ} (h : Shelter N F)
variable {q : ℕ} [NeZero q] (g : Tilt q) (t : ZMod q) {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y')

omit [NeZero N] in
private lemma turn {a : (ZMod q)ˣ} (v : Vane a) :
    HasSum (fun n => h.b v.γ n * (v.wave N t n hy - v.wave N t n hy'))
      (ZMod.stdAddChar (a.val * -t) *
        (F ((a.val.val / (q:ℝ)) +ᵥ point y hy) - F ((a.val.val / (q:ℝ)) +ᵥ point y' hy'))) := by
  have hh := (h.expand v.γ (v.w hy) (v.w hy')).mul_left (ZMod.stdAddChar (a.val * -t))
  rw [v.apply_w h.periodic, v.apply_w h.periodic] at hh
  convert! hh using 1
  ext n
  unfold Vane.wave
  ring

private lemma exp_fee {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-(2*π/x)))⁻¹ ≤ 1+x := by
  have hx' : 0 < 2*π/x := by positivity
  rw [Real.exp_neg]
  have hp := Real.one_lt_exp_iff.mpr hx'
  rw [← one_div,div_le_iff₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp))]
  field_simp
  have hh := Real.add_one_le_exp (2*π/x)
  rw [← le_sub_iff_add_le, div_le_iff₀ hx] at hh
  linarith [Real.two_le_pi]

include g in
private lemma cost {p : ℕ} (hp : p.Prime) (k : ℕ) (hR : g.R = (p^k)^2)
    (ht : IsUnit t) (hle : y' ≤ y) :
    ‖sweep t F (point y hy) - sweep t F (point y' hy')‖ ≤
      2 * N / (p:ℝ)^k * (h.bound * (2 * (1+N*q^2*y))) := by
  let x : ℝ := N*q^2*y
  have hN := NeZero.pos N
  have hq := NeZero.pos q
  have hx : 0 < x := by unfold x; positivity
  let r := Real.exp (-(2*π/x))
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hs : HasSum (fun n : ℕ => h.bound * (2 * r^n)) (h.bound * (2 * (1-r)⁻¹)) :=
    ((hasSum_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left _).mul_left _
  unfold sweep
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (g.stationary (N:=N) ht hp k hR hs ?_).trans ?_
  · intro a
    obtain ⟨v⟩ := (inferInstance : Nonempty (Vane a))
    refine ⟨fun n => h.b v.γ n * (v.wave N t n hy - v.wave N t n hy'), ?_, ?_⟩
    · intro n
      rw [norm_mul]
      refine mul_le_mul (h.small ..) ((norm_sub_le ..).trans ?_) (norm_nonneg _) h.nn
      rw [Vane.wave_norm,Vane.wave_norm,two_mul (r^n)]
      apply add_le_add le_rfl
      unfold r x
      gcongr
    · intro u
      convert! turn h t hy hy' (v.shift g N u) using 1
      funext n
      rw [Vane.wave_shift,Vane.wave_shift, h.congr (v.reduce_shift ..)]
      ring
  · have := h.nn
    gcongr
    exact exp_fee hx

variable (p : ℕ) [Fact p.Prime]

private def tilt (k : ℕ) : Tilt (p^k) where
  R := (p^(k/4))^2
  S := p^(k-k/4*2)
  mul := by rw [← pow_mul, ← pow_add]; congr 1; omega
  dvd := by rw [← pow_mul]; exact pow_dvd_pow _ (by omega)

private lemma fee_scale (k : ℕ) :
    (((p^k:ℕ):ℝ))^(1/4:ℝ) ≤ p * (p:ℝ)^(k/4) := by
  rw [Nat.cast_pow, ← pow_succ', ← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_natCast]
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out (p:=p.Prime)).one_lt.le
  apply Real.rpow_le_rpow_of_exponent_le hp
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by norm_num)]
  exact_mod_cast (by omega : k ≤ (k/4 + 1)*4)

lemma travel (k : ℕ) (t : ZMod (p^k)) (ht : IsUnit t) (hy : 0 < y) (hle : y ≤ cut (p^k)) :
    ‖sweep t F (seat (p^k)) - sweep t F (point y hy)‖ ≤
      (8 * N^2 * h.bound * p) * (((p^k:ℕ):ℝ))^(-1/8:ℝ) := by
  apply (cost h (tilt p k) t _ hy Fact.out (k/4) rfl ht hle).trans
  have hp := NeZero.pos p
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast NeZero.pos N
  set Q := (((p^k:ℕ):ℝ))
  have hQ : 1 ≤ Q := by unfold Q; exact_mod_cast Nat.one_le_pow _ _ hp
  have hpos : 0 < Q := by positivity
  have e : Q^2 * cut (p^k) = Q^(1/8:ℝ) := by
    change Q^2 * Q^(-15/8:ℝ) = _
    rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; norm_num
  rw [mul_assoc (N:ℝ) (Q^2), e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have := h.nn
  calc
    _ ≤ 2 * N * (h.bound * (2 * ((N:ℝ)*Q^(1/8:ℝ) + N*Q^(1/8:ℝ)))) := by
      gcongr
      exact one_le_mul_of_one_le_of_one_le hN (Real.one_le_rpow hQ (by norm_num))
    _ = 8*N^2*h.bound * Q^(-1/8:ℝ) * Q^(1/4:ℝ) := by
      rw [mul_assoc _ (Q^(-1/8:ℝ)), ← Real.rpow_add hpos, show (-1/8:ℝ)+1/4 = 1/8 by norm_num]
      ring
    _ ≤ 8*N^2*h.bound * Q^(-1/8:ℝ) * (p * (p:ℝ)^(k/4)) :=
      mul_le_mul_of_nonneg_left (fee_scale p k) (by positivity)
    _ = _ := by ring

open Filter Topology
open scoped Classical

include h in
lemma pulse_upper (B : ℕ) (hB : 0 < B) (hd : p ∣ B) :
    ∀ᶠ k : ℕ in atTop, ∀ χ : DirichletCharacter ℂ (p^k), χ.IsPrimitive →
      ∀ y (hy : 0 < y), y ≤ cut (p^k) →
        ‖pulse χ B F (seat (p^k)) - pulse χ B F (point y hy)‖ < 1/4 := by
  have T : Tendsto (fun k : ℕ => (((p^k:ℕ):ℝ))^(-1/8:ℝ)) atTop (𝓝 0) := by
    simp_rw [neg_div]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt
        (Fact.out (p:=p.Prime)).one_lt))
  filter_upwards [eventually_ge_atTop 3,
    ((T.const_mul (8*N^2*h.bound*p)).const_mul ((p:ℝ)^2 * B)).eventually
      (gt_mem_nhds (a:=1/4) (by norm_num))]
    with k hk ht χ hχ y hy hle
  apply lt_of_le_of_lt _ ht
  have reg := band_regular p k hk χ hχ B hd
  rw [pulse_sweep χ B reg, pulse_sweep χ B reg, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n:=fun _ => (8*N^2*h.bound*p) * (((p^k:ℕ):ℝ))^(-1/8:ℝ)) ?_).trans ?_
  · intro u _
    rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (travel h p k _ u.val.isUnit hy hle)
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
    have := h.nn
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast card_band p k hk χ hχ B hB

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich
