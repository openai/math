module

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Disk


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
open FP Filter Metric

variable {T : Target} {H k : ℕ} {o : Obs}

def tiny (H : ℕ) : ℝ := ((H:ℝ)^H)⁻¹

def feed (o : Obs) (f : ℂ → ℝ) : ℝ :=
  ((view o).map fun p => p.2 * f p.1).sum

def Listed (T : Target) (H k : ℕ) (o : Obs) : Prop :=
  ∃ (s : Finset ℂ) (pos : ℂ → ℂ) (mass : ℂ → ℝ) (K : Finset ℂ),
    (∀ z ∈ s, ‖z‖ ≤ H ∧ z ∈ T.poles) ∧
    (∀ z ∈ T.poles, ‖z‖ < H - (1:ℝ) → z ∈ s) ∧
    (∀ z ∈ s, dist (pos z) z ≤ 2 * tiny H ∧ |mass z - T.m z| ≤ 2 * tiny H) ∧
    K.card ≤ k ∧ ∀ r : ℝ, 0 ≤ r → ∀ f, Test Set.univ r f → (∀ z ∈ K, f z = 0) →
      |feed o f - ∑ z ∈ s, mass z * f (pos z)| ≤ 2 * tiny H * r

lemma pole_left {z : ℂ} (h : z ∈ T.poles) : z.re ≤ 1/2 :=
  le_of_not_gt (fun hz => Set.disjoint_left.mp T.spectrum.avoids h hz)

lemma pole_of_ne {z : ℂ} (h : T.m z ≠ 0) : z ∈ T.poles :=
  T.spectrum.support.symm.subset h

private theorem grow {f : ℝ → ℝ} {d : ℕ} (h : f =O[atTop] (· ^ d)) :
    ∀ᶠ H : ℕ in atTop, f H ≤ (H:ℝ)^(d+1) := by
  obtain ⟨c,-,hc⟩ := h.exists_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (hc.bound.and (eventually_ge_atTop c))] with H hH
  rw [pow_succ']
  refine le_trans ((le_abs_self _).trans hH.1) ?_
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  exact hH.2

structure Room (T : Target) (H : ℕ) : Prop where
  high : 600 ≤ H
  count : ((closedBall 0 H ∩ P5.poles T.Q).ncard : ℝ) ≤ (H:ℝ)^4
  mass : (∑ᶠ z ∈ closedBall 0 H, |T.m z|) ≤ (H:ℝ)^3

private theorem count_mass (r : Room T H) (s : Finset ℂ)
    (hs : ∀ z ∈ s, ‖z‖ ≤ H ∧ z ∈ T.poles) :
    1 + ∑ z ∈ s, (1 + |T.m z|) ≤ (H:ℝ)^5 := by
  rcases r with ⟨high,hc,hm⟩
  have hH : 3 ≤ H := by omega
  have ht := T.spectrum.finite H
  have hs' : s ⊆ ht.toFinset := by
    intro z hz
    rw [ht.mem_toFinset, Set.mem_inter_iff, mem_closedBall, dist_zero_right]
    exact hs z hz
  rw [Set.ncard_eq_toFinset_card _ ht] at hc
  have he : Function.support (fun z => |T.m z|) = P5.poles T.Q := by
    ext z
    simp [T.spectrum.support]
  rw [← finsum_mem_inter_support, he, finsum_mem_eq_finite_toFinset_sum _ ht] at hm
  apply le_trans (add_le_add_right
    (Finset.sum_le_sum_of_subset_of_nonneg hs' (by intros; positivity)) 1)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h3 : (3:ℝ) ≤ H := by exact_mod_cast hH
  have h1 : (1:ℝ) ≤ H := by linarith
  calc
    _ ≤ (H:ℝ)^4 + (H^4 + H^4) := add_le_add (one_le_pow₀ h1)
      (add_le_add hc (hm.trans (pow_le_pow_right₀ h1 (by norm_num))))
    _ = (H:ℝ)^4 * 3 := by ring
    _ ≤ _ := by rw [pow_succ _ 4]; gcongr

private lemma tiny_nonneg (H : ℕ) : 0 ≤ tiny H := by unfold tiny; positivity

private lemma margin (h : 600 ≤ H) :
    (H:ℝ)^5 * (2 * tiny H) ≤ tolerance H := by
  have h6 : (600:ℝ) ≤ H := by exact_mod_cast h
  have hp : (0:ℝ) < H := by linarith
  rw [tiny, ← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show (H:ℝ)^5 * 2 ≤ (H:ℝ)^6 by rw [pow_succ _ 5]; gcongr; linarith)
    (by positivity))
  rw [tolerance, ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul
    (by positivity) (by positivity), Real.log_inv, Real.log_pow, Real.log_pow, Real.log_exp]
  norm_num
  nlinarith [Real.log_natCast_nonneg H]

theorem Room.receives (b : Room T H) (ho : Listed T H k o) : Received T H k o := by
  obtain ⟨s,p,m,K,hs,hi,hpm,hK,herr⟩ := ho
  refine ⟨K, by exact_mod_cast hK, fun r hr f hf hz => ?_⟩
  have h0 := tiny_nonneg H
  rw [tsum_eq_sum (s := s)]
  swap
  · intro z hn
    by_cases hm : T.m z = 0
    · rw [hm, zero_mul]
    rw [hf.zero, mul_zero]
    exact fun h => hn (hi z (pole_of_ne hm)
      (h.resolve_right (not_lt_of_ge (pole_left (pole_of_ne hm)))))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (count_mass b _ hs) (by positivity : 0 ≤ 2 * tiny H)).trans
      (margin b.high)) hr)
  rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add
    (herr r hr f ⟨by simp, hf.bound, hf.lip⟩ hz) ?_)
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro z hz
  calc
    _ ≤ |m z * f (p z) - T.m z * f (p z)| +
        |T.m z * f (p z) - T.m z * f z| := abs_sub_le _ _ _
    _ ≤ 2 * tiny H * r + |T.m z| * (r * (2 * tiny H)) := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (hpm z hz).2 (hf.bound _) (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left
          ((hf.lip _ _).trans (mul_le_mul_of_nonneg_left (hpm z hz).1 hr)) (abs_nonneg _))
    _ = _ := by ring

theorem listed_received (T : Target) :
    ∀ᶠ H in atTop, ∀ k o, Listed T H k o → Received T H k o := by
  filter_upwards [grow T.spectrum.count, grow T.spectrum.mass, eventually_ge_atTop 600]
    with H hc hm hH k o
  exact Room.receives ⟨hH,hc,hm⟩

private lemma approx {x : ℝ} (hx : 0 < x) (z : ℂ) (a : ℝ) :
    ∃ p : Gauss × ℚ, dist (embed p.1) z ≤ 2*x ∧ |(p.2:ℝ) - a| ≤ 2*x := by
  have h (b : ℝ) : ∃ r : ℚ, |(r:ℝ) - b| < x := by
    obtain ⟨r,hr⟩ := Rat.denseRange_cast.exists_dist_lt b hx
    exact ⟨r, by rwa [dist_comm, Real.dist_eq] at hr⟩
  obtain ⟨r,hr⟩ := h z.re
  obtain ⟨i,hi⟩ := h z.im
  obtain ⟨q,hq⟩ := h a
  refine ⟨(⟨r,i⟩,q), ?_, hq.le.trans (by linarith)⟩
  rw [dist_eq_norm_sub]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re, Complex.sub_im, embed_re, embed_im]
  linarith

lemma listed_exists (T : Target) (H k : ℕ) (hH : 0 < H) :
    ∃ o, Listed T H k o := by
  have hx : 0 < tiny H := by unfold tiny; positivity
  choose p hp using fun z => approx hx z (T.m z)
  have ht := T.spectrum.finite H
  refine ⟨ht.toFinset.toList.map p, ht.toFinset, fun z => embed (p z).1,
    fun z => (p z).2, ∅, ?_, ?_, fun z _ => hp z, by simp, ?_⟩
  · intro z hz
    rwa [ht.mem_toFinset, Set.mem_inter_iff, mem_closedBall, dist_zero_right] at hz
  · intro z hz hn
    rw [ht.mem_toFinset, Set.mem_inter_iff, mem_closedBall, dist_zero_right]
    exact ⟨by linarith,hz⟩
  · intro r hr f _ _
    simp [feed, view, Function.comp_def]
    positivity

lemma received_exists (T : Target) (k : ℕ) :
    ∀ᶠ H in atTop, ∃ o, Received T H k o := by
  filter_upwards [listed_received T, eventually_gt_atTop 0] with H h hH
  obtain ⟨o,ho⟩ := listed_exists T H k hH
  exact ⟨o, h k o ho⟩

lemma Received.mono {j : ℕ} (h : Received T H k o) (hkj : k ≤ j) :
    Received T H j o := by
  obtain ⟨K,hK,g⟩ := h
  exact ⟨K,hK.trans (by exact_mod_cast hkj),g⟩

/-! ## Complex tests -/

def listen (o : Obs) (f : ℂ → ℂ) : ℂ :=
  (o.map fun p => (p.2:ℂ) * f (embed p.1)).sum

structure Trial (H : ℕ) (r : ℝ) (f : ℂ → ℂ) : Prop where
  zero (z) : z ∉ patch H → f z = 0
  bound (z) : ‖f z‖ ≤ r
  lip (z w) : ‖f z - f w‖ ≤ r * dist z w

def Guard (T : Target) (H : ℕ) (o : Obs) (K : Finset ℂ) : Prop :=
  ∀ {s : Finset ℂ}, (∀ z ∈ T.poles, ‖z‖ ≤ H → z ∈ s) →
  ∀ {r f}, Trial H r f → (∀ z ∈ K, f z = 0) →
    ‖listen o f - ∑ z ∈ s, (T.m z:ℂ) * f z‖ ≤ 2 * tolerance H * r

private lemma listen_apply (o : Obs) (f : ℂ → ℂ) (L : ℂ →L[ℝ] ℝ) :
    L (listen o f) = feed o (L ∘ f) := by
  induction o with
  | nil => simp [listen, feed, view]
  | cons p o ih =>
    change L ((p.2:ℂ) * _ + listen o f) = (p.2:ℝ) * _ + feed o (L ∘ f)
    rw [map_add, ih, ← Complex.ofReal_ratCast, ← Complex.real_smul, map_smul]
    rfl

lemma Received.guard (h : Received T H k o) :
    ∃ K, K.card ≤ k ∧ Guard T H o K := by
  obtain ⟨K,hK,g⟩ := h
  refine ⟨K, by exact_mod_cast hK, ?_⟩
  intro s hs r f hf hz
  have key (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
      |L (listen o f - ∑ z ∈ s, (T.m z:ℂ) * f z)| ≤ tolerance H * r := by
    have ht : Test (patch H) r (L ∘ f) :=
      ⟨fun z hn => by simp [hf.zero z hn],
       fun z => (hL _).trans (hf.bound z),
       fun z w => by
         rw [Function.comp_apply, Function.comp_apply, ← map_sub]
         exact (hL _).trans (hf.lip z w)⟩
    have he := g r ((norm_nonneg _).trans (hf.bound 0)) _ ht
      (fun z h => by simp [hz z h])
    rw [tsum_eq_sum (s := s)] at he
    · rw [map_sub, listen_apply, map_sum]
      simp only [← Complex.real_smul, map_smul]
      exact he
    · intro z hn
      by_cases hm : T.m z = 0
      · rw [hm, zero_mul]
      rw [ht.zero, mul_zero]
      rintro (hnm|hr)
      · exact hn (hs z (pole_of_ne hm) (by linarith))
      · exact (pole_left (pole_of_ne hm)).not_gt hr
  rw [mul_assoc, two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
    (key Complex.reCLM Complex.abs_re_le_norm) (key Complex.imCLM Complex.abs_im_le_norm))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
