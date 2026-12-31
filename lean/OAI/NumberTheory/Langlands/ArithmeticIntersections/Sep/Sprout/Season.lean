module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.Pack
public import OAI.NumberTheory.Langlands.Separation.Words

/-!
Parameters for the single-bath seed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sprout

open Filter Real Tensor Tri Coupon Separation
open scoped Classical

structure Season (c C H δ : ℝ) : Prop where
  cpos : 0 < c
  cone : 1 ≤ C
  hpos : 0 < H
  dpos : 0 < δ
  done_ : δ ≤ 1
  small : 10000*δ ≤ c/2
  deep : 20*δ * (4*H) ≤ (c/2)^2
  decay : ∀ a ∈ Set.Ioc (0 : ℝ) 1, 2*C*exp ((3-H-1/a)/C) ≤ δ^2*a^4

variable {c C H δ : ℝ}


private theorem wing {a : ℝ} (ha : 0 < a) (hC : 0 < C) :
    exp (-(1/a/C)) ≤ 24*C^4 * a^4 := by
  rw [exp_neg, one_div]
  have h := Real.pow_div_factorial_le_exp (1/a/C) (by positivity) 4
  norm_num [Nat.factorial] at h
  refine (inv_anti₀ (by positivity) h).trans (le_of_eq ?_)
  field_simp

theorem season (hc : 0 < c) (hC : 1 ≤ C) : ∃ H δ, Season c C H δ := by
  have h' : 0 < C := by linarith
  let k := min (min 1 (c/20000)) ((c/2)^2 / 80)
  have hk : 0 < k := by unfold k; positivity
  let f := 2*C*exp (3/C)*24*C^4
  have t := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1/C) (by positivity)).const_mul f
  rw [mul_zero] at t
  obtain ⟨H,hH,h⟩ := ((eventually_ge_atTop 1).and
    (t.eventually (ge_mem_nhds (pow_pos hk 2)))).exists
  change f * (_ * _) ≤ k^2 at h
  rw [rpow_two] at h
  have hp : 0 < H := by linarith
  have hδ : k/H ≤ min 1 (c/20000) :=
    (div_le_self hk.le hH).trans (min_le_left ..)
  obtain ⟨hd,hs⟩ := le_min_iff.mp hδ
  refine ⟨H, k/H, hc, hC, hp, by positivity, hd, by linarith, ?_, ?_⟩
  · have k₁ : k ≤ (c/2)^2 / 80 := min_le_right ..
    field_simp
    linarith
  · intro a ha
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity),
      show (3-H-1/a)/C = 3/C + -(1/C)*H + -(1/a/C) by ring, exp_add, exp_add]
    calc
      _ ≤ 2*C*(exp (3/C)*exp (-(1/C)*H)*(24*C^4*a^4))*H^2 := by
        gcongr
        exact wing ha.1 h'
      _ = f * (H^2 * exp (-(1/C)*H)) * a^4 := by unfold f; ring
      _ ≤ _ := by gcongr

def tailCost (C : ℝ) := 2*C*exp 1 + C

structure Stage (L m t : ℕ) (C H δ ε s l μ : ℝ) : Prop where
  mpos : 0 < m
  epos : 0 < ε
  ample : Ample δ μ (4*s)
  many : (t : ℝ) + m + 1 ≤ 4*s
  large : H ≤ s
  four : 4 ≤ s
  one : 1 ≤ l
  card : 2 ≤ Fintype.card (Words L m)
  s_card : log (Fintype.card (Words L m)) = s^2
  l_card : log (Fintype.card (Bits L)) = l^2
  scale : s^2 = m * l^2
  gate : 16*(s*H) * (2*C + μ*s) ≤ (s*ε)^2
  call : ∀ t ∈ Set.Ioc 0 (4*(s*H)),
    2*C*l * exp ((l^2/l - t)/(C*l)) + μ*s ≤
      tailCost C * l * exp (-t/(tailCost C*l))


private theorem call {μ r l : ℝ} (hr : 0 < r) (hC : 1 ≤ C) (hl : 0 < l)
    (hm : μ ≤ C * exp (-(4*(r*H))/C) / r)
    (t : ℝ) (ht : t ∈ Set.Ioc 0 (4*(l*r*H))) :
    2*C*l * exp ((l^2/l - t)/(C*l)) + μ*(l*r) ≤
      tailCost C * l * exp (-t/(tailCost C*l)) := by
  have hc : 0 < C := by linarith
  have hb : C ≤ tailCost C := le_add_of_nonneg_left (by positivity)
  have hp := hc.trans_le hb
  have first : (l^2/l - t)/(C*l) ≤ 1 + -t/(C*l) := by
    field_simp
    nlinarith
  have err : μ*(l*r) ≤ C*l*exp (-t/(C*l)) := by
    calc
      _ ≤ (C * exp (-(4*(r*H))/C) / r)*(l*r) := by gcongr
      _ = C*l*exp (-(4*(l*r*H))/(C*l)) := by field_simp
      _ ≤ _ := by gcongr; exact ht.2
  calc
    _ ≤ 2*C*l * exp (1 + -t/(C*l)) + C*l*exp (-t/(C*l)) :=
      add_le_add (by gcongr) err
    _ = tailCost C * l * exp (-t/(C*l)) := by rw [exp_add]; unfold tailCost; ring
    _ ≤ _ := by
      rw [neg_div, neg_div]
      have := ht.1
      gcongr

theorem Season.stage (h : Season c C H δ)
    {m : ℕ} (hm : 0 < m) (t : ℕ) {ε} (he : 0 < ε) :
    ∀ᶠ L in atTop, ∃ s l μ, Stage L m t C H δ ε s l μ := by
  have hp := h.hpos
  have hc := zero_lt_one.trans_le h.cone
  have ht : 0 < log 2 := log_pos (by norm_num)
  let l (L : ℕ) := √(↑L * log 2)
  let r := √(m:ℝ)
  have hr : 0 < r := by unfold r; positivity
  let s (L : ℕ) := l L * r
  have tl : Tendsto l atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const ht)
  have ts : Tendsto s atTop atTop := tl.atTop_mul_const hr
  have t4 := ts.const_mul_atTop (show (0:ℝ) < 4 by norm_num)
  let μ := min (C * exp (-(4*(r*H))/C) / r) (ε^2 / (32*H))
  have hu : 0 < μ := by unfold μ; positivity
  filter_upwards [t4.eventually (ample h.dpos h.done_ hu (t+m)),
    ts.eventually (eventually_ge_atTop H),
    ts.eventually (eventually_ge_atTop 4),
    tl.eventually (eventually_ge_atTop 1),
    ts.eventually (eventually_ge_atTop (2*C/μ)), eventually_gt_atTop 0]
    with L ma large four one huge hL
  have hl : 0 < l L := zero_lt_one.trans_le one
  have hs : 0 < s L := hp.trans_le large
  have l2 : l L ^2 = L * log 2 := sq_sqrt (by positivity)
  have scale : s L ^2 = m * l L ^2 := by
    unfold s
    rw [mul_pow, show r^2 = (m:ℝ) from sq_sqrt (by positivity), mul_comm]
  refine ⟨s L,l L,μ,hm,he,ma.1,by simpa using ma.2,large,four,one,?_,?_,?_,scale,
    ?_,call hr h.cone hl (min_le_left ..)⟩
  · rw [card_words]
    exact Nat.le_self_pow (by positivity) _
  · rw [card_words, Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_mul, scale, l2, mul_assoc]
  · rw [card_bits, Nat.cast_pow, Nat.cast_ofNat, log_pow, l2]
  · have small : 2*C ≤ μ*s L := (div_le_iff₀' hu).mp huge
    calc
      _ ≤ 16*(s L*H) * (μ*s L + μ*s L) := by gcongr
      _ = s L^2 * (32*H*μ) := by ring
      _ ≤ _ := by
        rw [mul_pow (s L)]
        exact mul_le_mul_of_nonneg_left
          ((le_div_iff₀' (show 0 < 32*H by positivity)).mp (min_le_right ..)) (sq_nonneg _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sprout
