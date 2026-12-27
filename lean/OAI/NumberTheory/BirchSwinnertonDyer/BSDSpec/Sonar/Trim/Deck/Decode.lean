module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Deck.Select

/-!
# The decoder estimate
-/

@[expose] public noncomputable section

/-!
## Decoder estimate for low-rank perturbations
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Sonar.Trim.Deck

open Matrix Finset
open scoped BigOperators

variable {n : ℕ}

open scoped Real

lemma absorb {x y d : ℝ} (hy : 0 ≤ y) (hd : 0 ≤ d) (h : d ≤ 1/2)
    (hxy : x^2 ≤ y^2 + d*x^2) :
    x ≤ (1+d)*y := by
  apply le_of_sq_le_sq _ (by positivity)
  have e : 1 ≤ (1+d)^2 * (1-d) := by
    have p : d + d^2 ≤ 1 := by nlinarith only [hd,h]
    linarith only [mul_le_mul_of_nonneg_left p hd]
  have q : (1-d)*x^2 ≤ y^2 := by linarith only [hxy]
  calc
    _ ≤ ((1+d)^2 * (1-d))*x^2 := le_mul_of_one_le_left (sq_nonneg _) e
    _ ≤ (1+d)^2 * y^2 := by rw [mul_assoc]; gcongr
    _ = _ := by rw [mul_pow]

section

variable {C s : ℝ} {P B T : Sq n}
variable (hC : 0 ≤ C) (hs₀ : √((P-B).rank / (n:ℝ)) ≤ s) (hd : 16*C^2*s ≤ 1/2)
include hC hs₀ hd

lemma rank_upper (ht : Sonar.Trim C P T) :
    hs T ≤ (1+16*C^2*s)*hs B := by
  have hs' : 0 ≤ s := (Real.sqrt_nonneg _).trans hs₀
  apply absorb (hs_nonneg _) (by positivity) hd
  obtain ⟨d,rfl⟩ := trim_eq_keep ht
  obtain ⟨e⟩ := svd B
  apply (loss d (cut C d.s) (P-B).rank).trans
  refine add_le_add (pow_le_pow_left₀ (hs_nonneg _) ?_ _) ?_
  · simpa only [tail_zero] using interlace_hs d e (a:=(P-B).rank) (b:=0) (by simp)
  calc
    _ ≤ s * (4*C*hs (keep C d))^2 :=
      mul_le_mul hs₀ (pow_le_pow_left₀ (fourth_nonneg _) (fourth_keep hC d) _) (sq_nonneg _) hs'
    _ = _ := by ring

lemma rank_crude (ht : Sonar.Trim C P T) : hs T ≤ 2*hs B :=
  (rank_upper hC hs₀ hd ht).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hd]) (hs_nonneg _))

omit hC hd in
lemma twice :
    √(↑(2*(P-B).rank) / (n:ℝ)) ≤ 2*s := by
  push_cast
  rw [mul_div_assoc, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num) hs₀ (Real.sqrt_nonneg _) (by norm_num)

variable (hb : fourth B ≤ 2*C*hs B)
include hb

omit hC in
lemma pre_lower (d : SVD P) : hs B ≤ (1+16*C^2*s)*hs (tail d (P-B).rank) := by
  have hs' : 0 ≤ s := (Real.sqrt_nonneg _).trans hs₀
  apply absorb (hs_nonneg _) (by positivity) hd
  obtain ⟨e⟩ := svd B
  have l := loss e 0 (2*(P-B).rank)
  rw [tail_zero] at l
  apply l.trans
  refine add_le_add (pow_le_pow_left₀ (hs_nonneg _) (interlace_hs e d ?_) _) ?_
  · rw [← neg_sub P B, rank_neg]; omega
  calc
    _ ≤ (4*s)*(2*C*hs B)^2 :=
      mul_le_mul ((twice hs₀).trans (by gcongr; norm_num))
        (pow_le_pow_left₀ (fourth_nonneg _) hb _) (sq_nonneg _) (by positivity)
    _ = _ := by ring

lemma cut_le (d : SVD P) : cut C d.s ≤ (P-B).rank := by
  apply (cut_min C d.s).2
  apply (pass_iff hC d _).mpr
  obtain ⟨e⟩ := svd B
  calc
    _ ≤ fourth B := by
      simpa only [tail_zero] using interlace_fourth d e (a:=(P-B).rank) (b:=0) (by simp)
    _ ≤ _ := hb
    _ ≤ 2*C*(2*hs (tail d (P-B).rank)) :=
      mul_le_mul_of_nonneg_left ((pre_lower hs₀ hd hb d).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hd]) (hs_nonneg _))) (by positivity)
    _ = _ := by ring

lemma rank_lower (ht : Sonar.Trim C P T) : hs B ≤ (1+16*C^2*s)*hs T := by
  obtain ⟨d,rfl⟩ := trim_eq_keep ht
  have hs' : 0 ≤ s := (Real.sqrt_nonneg _).trans hs₀
  refine (pre_lower hs₀ hd hb d).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact interlace_hs d d (by simpa using cut_le hC hs₀ hd hb d)

lemma rank_scalar (ht : Sonar.Trim C P T) : |hs T - hs B| ≤ 16*C^2*s * hs B := by
  have hs' : 0 ≤ s := (Real.sqrt_nonneg _).trans hs₀
  rcases le_total (hs T) (hs B) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [rank_lower hC hs₀ hd hb ht,
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 16*C^2*s)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [rank_upper hC hs₀ hd ht]

lemma rank_vector (ht : Sonar.Trim C P T) : hs (T-B) ≤ 16*C*√s * hs B := by
  have hs' : 0 ≤ s := (Real.sqrt_nonneg _).trans hs₀
  have hr : (T-B).rank ≤ 2*(P-B).rank := by
    rw [show T-B = P-B-(P-T) by abel, two_mul]
    obtain ⟨d,rfl⟩ := trim_eq_keep ht
    exact (rank_sub_le ..).trans (Nat.add_le_add le_rfl
      ((rank_head d _).trans (cut_le hC hs₀ hd hb d)))
  have hf : fourth T ≤ 4*C*(2*hs B) := by
    have hx : fourth T ≤ 4*C*hs T := by
      obtain ⟨d,rfl⟩ := trim_eq_keep ht
      exact fourth_keep hC d
    exact hx.trans (mul_le_mul_of_nonneg_left (rank_crude hC hs₀ hd ht) (by positivity))
  have hg : fourth (T-B) ≤ 10*C*hs B :=
    (fourth_sub ..).trans (by linarith only [hb,hf])
  have := hs_nonneg B
  refine le_of_sq_le_sq ((rank_loss _).trans ?_) (by positivity)
  calc
    _ ≤ (2*s) * (10*C*hs B)^2 :=
      mul_le_mul (le_trans (by gcongr) (twice hs₀))
        (pow_le_pow_left₀ (fourth_nonneg _) hg _) (sq_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_pow (16*C*√s), mul_pow (16*C), Real.sq_sqrt hs']
      linarith only [show 0 ≤ C^2*s*hs B^2 by positivity]

end

end BSDSpec.Sonar.Trim.Deck


namespace BSDSpec.Sonar.Trim.Deck

open Matrix Finset
open scoped BigOperators

variable {n : ℕ}

open scoped Real

lemma nuclear_vanish {E : Sq n} (h : nuclear E ≤ 0) : E = 0 := by
  obtain ⟨⟨U,V,s,hn,_,rfl⟩⟩ := svd E
  rw [nuclear_frame _ _ _ hn] at h
  have e : s = 0 := by
    ext i
    apply le_antisymm _ (hn i)
    rw [expec, div_le_iff₀ (by exact_mod_cast i.pos : (0:ℝ) < n), zero_mul] at h
    exact (single_le_sum (fun j _ => hn j) (mem_univ i)).trans h
  simp [e,withDiag]

lemma mixed {A t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t)
    {g : Fin n → ℝ} (hg : ∀ i, 0 ≤ g i)
    (h1 : (𝔼 i, g i) ≤ t^3 * A)
    (h2 : (𝔼 i, g i ^ 2) ≤ (t*A)^2)
    (U V : Uni n) (M : Sq n) :
    |tr (M * (withDiag U V g)ᴴ)| ≤ fourth M * t^2 * A := by
  let k i := √(g i)
  have kk : k*k = g := funext fun i => Real.mul_self_sqrt (hg i)
  let X := withDiag U U k
  let Y := withDiag U V k
  have e : X*Y = withDiag U V g := by rw [frame_mul,kk]
  have hX : hs X ^ 2 ≤ t^3 * A := by simpa [X,hs_frame,k,Real.sq_sqrt (hg _)]
  have hY : fourth Y ^ 2 ≤ t*A := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← pow_mul, show (2:ℕ)*2 = 4 from rfl, fourth_frame]
    simpa only [k, show (4:ℕ)=2*2 from rfl, pow_mul, Real.sq_sqrt (hg _)]
  rw [← e, conjTranspose_mul, ← mul_assoc]
  refine (tr_cauchy ..).trans ((mul_le_mul_of_nonneg_right (hs_mul ..) (hs_nonneg _)).trans ?_)
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_sq_le_sq ?_ (by positivity)) (fourth_nonneg _)
  rw [mul_pow]
  exact (mul_le_mul hY hX (sq_nonneg _) (by positivity)).trans_eq (by ring)

lemma softer {A t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) {E : Sq n}
    (h : nuclear E ≤ t^3 * A) :
    ∃ G : Sq n,
      ((E-G).rank : ℝ) / n ≤ 8*t^4 ∧
      hs G ≤ t*A ∧
      fourth G ≤ A/4 ∧
      (∀ M, |tr (M * Gᴴ)| ≤ fourth M * t^2 * A) := by
  rcases le_or_gt (nuclear E) 0 with he | he
  · rw [nuclear_vanish he]
    refine ⟨0, ?_⟩
    simp [hs_zero, fourth_zero, tr]
    exact ⟨by positivity, by positivity, by positivity, fun M => by have := fourth_nonneg M; positivity⟩
  have hp := he.trans_le h
  have hAp : 0 < A := hA.lt_of_ne (by rintro rfl; simp at hp)
  have htp : 0 < t := ht.lt_of_ne (by rintro rfl; simp at hp)
  obtain ⟨⟨U,V,s,hn,_,rfl⟩⟩ := svd E
  rw [nuclear_frame _ _ _ hn] at h
  let u := A/(8*t)
  have hu : 0 < u := by unfold u; positivity
  let g i := if s i ≤ u then s i else 0
  have hg (i) : 0 ≤ g i := by unfold g; split; exact hn _; exact le_rfl
  have hgu (i) : g i ≤ u := by unfold g; split; assumption; exact hu.le
  have h1 : (𝔼 i, g i) ≤ t^3*A := by
    refine le_trans (expect_le_expect fun i _ => ?_) h
    unfold g; split; exact le_rfl; exact hn _
  have hm (k : ℕ) : (𝔼 i, g i ^ (k+1)) ≤ u^k * (t^3*A) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (pow_nonneg hu.le _))
    rw [mul_expect]
    refine expect_le_expect fun i _ => ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hg _) (hgu _) _) (hg _)
  have h2 : (𝔼 i, g i ^ 2) ≤ (t*A)^2 := by
    refine (hm 1).trans ?_
    rw [show u^1 * (t^3*A) = (t*A)^2 / 8 by unfold u; field_simp]
    exact div_le_self (sq_nonneg _) (by norm_num)
  refine ⟨withDiag U V g, ?_, ?_, ?_, mixed hA ht hg h1 h2 U V⟩
  · rw [frame_sub, rank_frame]
    apply le_of_mul_le_mul_left _ hu
    calc
      _ = 𝔼 i, if (s-g) i ≠ 0 then u else 0 := by
        rw [expec, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_comm u]
      _ ≤ 𝔼 i, s i := by
        refine expect_le_expect fun i _ => ?_
        split
        · next h =>
            by_contra! hi
            exact h (by simp [g,hi.le])
        exact hn _
      _ ≤ _ := h.trans_eq (by unfold u; field_simp)
  · apply le_of_sq_le_sq _ (by positivity)
    rwa [hs_frame]
  · rw [← pow_le_pow_iff_left₀ (fourth_nonneg _) (by positivity)
      (show (4:ℕ) ≠ 0 by decide), fourth_frame]
    refine (hm 3).trans ?_
    rw [show u^3 * (t^3*A) = (A/4)^4 / 2 by unfold u; field_simp; norm_num]
    exact div_le_self (by positivity) (by norm_num)

lemma gentle {A t r C : ℝ} {M P : Sq n} (hC : 1 ≤ C) (hr : 0 ≤ r)
    (ha : hs M ≤ A) (ht : 0 ≤ t) (ht' : t ≤ 1/4) (hm : fourth M ≤ C*hs M)
    (hb : Blurs (P-M) (r*n) (t^3*A)) :
    ∃ B : Sq n,
      √((P-B).rank / (n:ℝ)) ≤ √r + 3*t^2 ∧
      hs B ≤ 2*A ∧
      hs (B-M) ≤ t*A ∧
      (hs M = A → fourth B ≤ 2*C*hs B ∧ |hs B - hs M| ≤ 3*C*t^2*A) := by
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hA := (hs_nonneg _).trans ha
  obtain ⟨U,hU,he⟩ := hb
  obtain ⟨G,hj,hG,hF,hT⟩ := softer hA ht he
  refine ⟨M+G, ?_, ?_, by simpa, fun hma => ⟨?_,?_⟩⟩
  · rw [show P - (M+G) = U + (P-M-U-G) by abel]
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hu : (U.rank:ℝ) / n ≤ r := by
      rcases (Nat.cast_nonneg (α:=ℝ) n).eq_or_lt with hn | hn
      · simpa [← hn]
      exact (div_le_iff₀ hn).mpr hU
    calc
      _ ≤ (↑U.rank + (P-M-U-G).rank : ℝ) / n := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast rank_add_le ..) (by positivity)
      _ ≤ r + 8*t^4 := by rw [add_div]; exact add_le_add hu hj
      _ ≤ _ := by
        linarith only [Real.sq_sqrt hr, show 0 ≤ √r * t^2 by positivity, show 0 ≤ t^4 by positivity]
  · exact (hs_add ..).trans ((add_le_add ha hG).trans
      (by nlinarith only [ht',hA]))
  · have hl := hs_sub (M+G) G
    rw [add_sub_cancel_right, hma] at hl
    have hl' : 3*A/4 ≤ hs (M+G) := by nlinarith only [hl,ht',hG,hA]
    rw [hma] at hm
    refine (fourth_add ..).trans ((add_le_add hm hF).trans ?_)
    nlinarith only [hl', hA, hC]
  · rw [hma] at hm ⊢
    have hp : 0 ≤ hs (M+G) + A := add_nonneg (hs_nonneg _) hA
    rcases hp.eq_or_lt with hz | hp
    · rw [show hs (M+G) = A by linarith only [hz,hA,hs_nonneg (M+G)], sub_self, abs_zero]
      positivity
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = |hs (M+G)^2 - A^2| := by rw [sq_sub_sq, abs_mul, abs_of_pos hp, mul_comm]
      _ ≤ 2*(C*A*t^2*A) + (t*A)^2 := by
        rw [hs_expand, hma, add_assoc, add_sub_cancel_left]
        refine (abs_add_le ..).trans ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonneg (sq_nonneg (hs G))]
        exact add_le_add (mul_le_mul_of_nonneg_left ((hT M).trans (by gcongr)) (by norm_num))
          (pow_le_pow_left₀ (hs_nonneg _) hG _)
      _ ≤ 3*C*t^2*A*A := by
        linarith only [mul_le_mul_of_nonneg_right hC (sq_nonneg (t*A))]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hs_nonneg _)) (by positivity)

end BSDSpec.Sonar.Trim.Deck


namespace BSDSpec.Sonar.Trim.Deck

open Matrix Finset
open scoped BigOperators

variable {n : ℕ}

open scoped Real

lemma split_scale {a η d : ℝ} (hη : 0 ≤ η) (hd : 0 < d) :
    ∃ A t : ℝ, a ≤ A ∧ 0 ≤ t ∧ t ≤ d ∧ η = t^3 * A ∧ (a = A ∨ A = η / d^3) := by
  rcases le_or_gt a (η / d^3) with h | h
  · exact ⟨_, d, h, hd.le, le_rfl, by field_simp, Or.inr rfl⟩
  have hap : 0 < a := lt_of_le_of_lt (by positivity) h
  let t := (η / a) ^ (1/3 : ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  have e : t^3 = η / a := by
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ η/a)]
    norm_num
  refine ⟨a,t,le_rfl,ht,?_,by rw [e, div_mul_cancel₀ _ hap.ne'],Or.inl rfl⟩
  rw [← pow_le_pow_iff_left₀ ht hd.le (show (3:ℕ) ≠ 0 by decide), e, div_le_iff₀ hap, mul_comm]
  exact (div_le_iff₀ (by positivity)).mp h.le

lemma split_weights {a t η : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (he : η = t^3*a) :
    a^(1/3 : ℝ) * η^(2/3 : ℝ) = a*t^2 ∧ a^(2/3 : ℝ) * η^(1/3 : ℝ) = a*t := by
  rw [he,mul_comm (t^3)]
  constructor <;>
    rw [Real.mul_rpow ha (by positivity), ← mul_assoc,
      ← Real.rpow_add_of_nonneg ha (by norm_num) (by norm_num), ← Real.rpow_natCast_mul ht] <;>
    norm_num

lemma choose_d (C : ℝ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/4 ∧ ∀ {t r : ℝ}, 0 ≤ t → t ≤ d → r ≤ d^2 →
      16*C^2*(√r + 3*t^2) ≤ 1/2 := by
  let d := 1/(4 + 128*C^2)
  have hd : 0 < d := by unfold d; positivity
  have hu : d ≤ 1/4 := one_div_le_one_div_of_le (by norm_num)
    (le_add_of_nonneg_right (by positivity))
  refine ⟨d, hd, hu, ?_⟩
  intro t r ht ht' hr
  have hr' := (Real.sqrt_le_iff.mpr ⟨hd.le,hr⟩)
  calc
    _ ≤ 16*C^2*(4*d) := by
      exact mul_le_mul_of_nonneg_left (by nlinarith only [ht,ht',hu,hr']) (by positivity)
    _ ≤ _ := by unfold d; field_simp; linarith

section

variable {C t r : ℝ} {M P B T : Sq n}

/-- Combining rank error with the soft part of the nuclear error. -/
lemma blend
    (hC : 1 ≤ C) (ht : 0 ≤ t)
    (hj : √((P-B).rank / (n:ℝ)) ≤ √r + 3*t^2)
    (hd : 16*C^2*(√r + 3*t^2) ≤ 1/2)
    (hB : hs B ≤ 2*hs M)
    (hv : hs (B-M) ≤ t*hs M)
    (h : fourth B ≤ 2*C*hs B ∧ |hs B - hs M| ≤ 3*C*t^2*hs M)
    (hT : Sonar.Trim C P T) :
    |hs T - hs M| ≤ 100*C^2*(hs M*√r + hs M*t^2) ∧
    hs (T-M) ≤ 100*C^2*(hs M*√(√r) + hs M*t) := by
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hC' : C ≤ C^2 := by nlinarith only [hC]
  have ha := hs_nonneg M
  constructor
  · calc
      _ ≤ 16*C^2*(√r+3*t^2)*hs B + 3*C*t^2*hs M :=
        (abs_sub_le _ (hs B) _).trans (add_le_add (rank_scalar hC₀ hj hd h.1 hT) h.2)
      _ ≤ 16*C^2*(√r+3*t^2)*(2*hs M) + 3*C^2*t^2*hs M := by gcongr
      _ ≤ _ := by
        linarith only [show 0 ≤ C^2*√r*hs M by positivity, show 0 ≤ C^2*t^2*hs M by positivity]
  · have hq : √(√r+3*t^2) ≤ √(√r)+2*t := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      linarith only [Real.sq_sqrt (Real.sqrt_nonneg r), show 0 ≤ √(√r)*t by positivity, sq_nonneg t]
    rw [← sub_add_sub_cancel T B M]
    have hb := hs_nonneg B
    calc
      _ ≤ 16*C*√(√r+3*t^2)*hs B + t*hs M :=
        (hs_add ..).trans (add_le_add (rank_vector hC₀ hj hd h.1 hT) hv)
      _ ≤ 16*C^2*(√(√r)+2*t)*(2*hs M) + C^2*(t*hs M) :=
        add_le_add (by gcongr) (le_mul_of_one_le_left (by positivity) (hC.trans hC'))
      _ ≤ _ := by
        linarith only [show 0 ≤ C^2*√(√r)*hs M by positivity, show 0 ≤ C^2*t*hs M by positivity]

end

lemma decoder : ∀ {C : ℝ}, 1 ≤ C →
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ {n : ℕ} {M P : Sq n} {r η : ℝ}, fourth M ≤ C * hs M →
        0 ≤ r → r ≤ c → Blurs (P-M) (r*n) η →
        (|reading C P - hs M| ≤
          K * (hs M * r ^ (1/2 : ℝ) + hs M ^ (1/3 : ℝ) * η ^ (2/3 : ℝ) + η)) ∧
        (∀ {T : Sq n}, Sonar.Trim C P T → hs (T-M) ≤
          K * (hs M * r ^ (1/4 : ℝ) + hs M ^ (2/3 : ℝ) * η ^ (1/3 : ℝ) + η)) := by
  intro C hC
  obtain ⟨d, hd, hu, h⟩ := choose_d C
  let K := max (100*C^2) (5/d^3)
  have hlo : 100*C^2 ≤ K := le_max_left ..
  have hhi : 5/d^3 ≤ K := le_max_right ..
  have hK : 0 < K := lt_of_lt_of_le (by positivity) hhi
  refine ⟨d^2,K,by positivity,hK,?_⟩
  intro n M P r η hm hr hr' hb
  have hη : 0 ≤ η := by
    obtain ⟨_,_,h⟩ := hb
    exact (nuclear_nonneg _).trans h
  have ha := hs_nonneg M
  rw [← Real.sqrt_eq_rpow,
    show r^(1/4 : ℝ) = √(√r) by rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hr]; norm_num]
  obtain ⟨T,hT⟩ := exists_trim P C
  rw [reading_eq hT]
  obtain ⟨A,t,hA,ht,ht',he,halt⟩ := split_scale (a:=hs M) hη hd
  rw [he] at hb
  obtain ⟨B,hj,hB,hv,hb'⟩ := gentle hC hr hA ht (ht'.trans hu) hm hb
  have hs' := h ht ht' hr'
  rcases halt with rfl | rfl
  · rw [(split_weights ha ht he).1, (split_weights ha ht he).2]
    constructor
    · refine (blend hC ht hj hs' hB hv (hb' rfl) hT).1.trans ?_
      exact mul_le_mul hlo (le_add_of_nonneg_right hη) (by positivity) hK.le
    · intro U hU
      refine (blend hC ht hj hs' hB hv (hb' rfl) hU).2.trans ?_
      exact mul_le_mul hlo (le_add_of_nonneg_right hη) (by positivity) hK.le
  · have hcrude {U x} (hU : Sonar.Trim C P U) (hx : 0 ≤ x) :
        hs U + hs M ≤ K*(x+η) := by
      calc
        _ ≤ 5/d^3 * η := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
          linarith only [rank_crude (zero_le_one.trans hC) hj hs' hU, hB, hA]
        _ ≤ _ := mul_le_mul hhi (le_add_of_nonneg_left hx) hη hK.le
    constructor
    · refine le_trans ?_ (hcrude hT (by positivity))
      rw [abs_le]
      constructor <;> linarith only [hs_nonneg T,ha]
    · intro U hU
      exact (hs_sub ..).trans (hcrude hU (by positivity))

end BSDSpec.Sonar.Trim.Deck

end OAI.NumberTheory.BirchSwinnertonDyer
