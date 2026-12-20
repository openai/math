module
public import OAI.NumberTheory.HeckeWeil.AR.GapSum
public import OAI.NumberTheory.BSD.C04.G.S.Forecast
public import OAI.NumberTheory.BSD.C04.G.I.RoundFacts
public import OAI.NumberTheory.HeckeWeil.M.Gauss.Mills

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.G.Search

open ShaFiniteness HeckeWeil.AR MeasureTheory Real
open scoped Round BigOperators

variable {b : GRW} {L J : Type*} [RankLat L] [RankLat J]

lemma sepGap (hJ : total J = 1) (x y : F J) {u v : ℝ} (h : u ≤ v) :
    (v - u) * gap (cut x v) (cut y u) ≤ dist x y := calc
  _ = ∫ _t in Set.Icc u v, gap (cut x v) (cut y u) := by
    rw [setIntegral_const, volume_real_Icc, max_eq_left (sub_nonneg.mpr h), smul_eq_mul]
  _ ≤ ∫ t in Set.Icc u v, gap (cut x t) (cut y t) :=
    setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_gap_cut x y).integrableOn measurableSet_Icc
      (fun _ ht => gap_mono (antitone_cut x ht.2) (antitone_cut y ht.1))
  _ ≤ ∫ t, gap (cut x t) (cut y t) :=
    setIntegral_le_integral (integrable_gap_cut x y) (by filter_upwards with t using gap_nonneg ..)
  _ ≤ _ := by
    rw [integral_gap_cut]
    simpa [rate_F, hJ] using (gap_le_d1 x y).trans (d1_le x y)

open HeckeWeil.M.Gauss (tail tail_sub dens_eq) in
lemma tailStd {G : F L → F J} (hG : IsoGauss G)
    {x : F L} {s : ℝ} (hs : 0 < s) (h : size x = s) (t : ℝ) :
    len (cut (G x) (s * t)) = tail t := by
  have e := hG.tail (dil (s⁻¹) x) t
  rw [hG.map_dil, cut_dil (by positivity), size_dil (by positivity), h, inv_mul_cancel₀ hs.ne'] at e
  simpa [mul_comm, tail] using e

lemma cardTag (r : Round b) :
    (Fintype.card (Tag r) : ℝ) ≤ r.U ^ 6 := by
  simp only [Tag, Fintype.card_prod, Fintype.card_pi, Round.Label, Round.Grid,
    Fintype.card_fin, ← r.countTail_zero]
  money

variable {r : Round b} {j : r.J} {z : ℝ}

/-- Stronger than `Moments`, for changing the join. -/
def Tiny (r : Round b) := exp (-(r.T : ℝ) ^ 3 / 3)

structure Fine (r : Round b) (j : r.J) : Prop where
  mean : |r.mean j - r.m j| ≤ Tiny r
  sd : |r.sd j - r.sigma j| ≤ Tiny r

attribute [local money_unfold] Tiny

namespace Fine
variable (hf : Fine r j)
include hf

lemma mean_pos : 0 < r.mean j := by money only [hf.mean]

lemma sd_pos : 0 < r.sd j := by money only [hf.sd]

lemma moments : r.Moments j := by
  unfold Round.Moments
  money only [hf.mean, hf.sd]

lemma slope_le : |r.T * r.mean j / r.sd j - r.lam j| ≤ 1 := by
  rw [show r.T * r.mean j / r.sd j - r.lam j = r.T * (r.mean j - r.m j) / r.sd j -
      r.lam j * (r.sd j - r.sigma j) / r.sd j by
    have := hf.sd_pos
    have := r.sigma_pos j
    unfold Round.lam
    field_simp
    ring]
  have h : (r.T:ℝ)⁻¹ ≤ r.sd j := by money only [hf.sd]
  apply (abs_sub _ _).trans
  rw [abs_div, abs_mul, abs_div, abs_mul]
  calc
    _ ≤ |(r.T : ℝ)| * Tiny r / |r.sd j| + |r.lam j| * Tiny r / |r.sd j| := by
      gcongr
      · exact hf.mean
      · exact hf.sd
    _ ≤ _ := by money only [h]

lemma gap_close {G : F L → F J} (hG : IsoGauss G) (hz : exp |z| ≤ r.k)
    {x y : F L} (hx : size x = r.sd j) (h : dist x y ≤ Tiny r) :
    gap (cut (G x) (r.sd j * r.thresh z)) (cut (G y) (r.sigma j * r.thresh z))
      ≤ exp (-(r.T : ℝ)^3 / 10) := by
  let d := exp (-(r.T : ℝ)^3 / 8)
  let u := r.sigma j * r.thresh z
  let v := r.sd j * (r.thresh z + d)
  have huv : exp (-(r.T : ℝ)^3 / 7) ≤ v - u := by
    rw [show v - u = r.sd j * d + (r.sd j - r.sigma j) * r.thresh z by dsimp [v, u]; ring]
    money only [hz, hf.sd]
  have ht : 0 ≤ r.thresh z := by money only [hz]
  have hd : r.thresh z ≤ r.thresh z + d := le_add_of_nonneg_right (exp_pos _).le
  have h1 : gap (cut (G x) (r.sd j * r.thresh z)) (cut (G x) v) ≤ d := by
    rw [gap_of_ge (antitone_cut _ (mul_le_mul_of_nonneg_left hd hf.sd_pos.le)),
      tailStd hG hf.sd_pos hx, tailStd hG hf.sd_pos hx]
    apply (HeckeWeil.M.Gauss.tail_sub ht hd).trans
    rw [add_sub_cancel_left, HeckeWeil.M.Gauss.dens_eq]
    money only
  have h2 : gap (cut (G x) v) (cut (G y) u) ≤ d := by
    have hs := sepGap hG.rank (G x) (G y) (sub_nonneg.mp ((exp_pos _).le.trans huv))
    rw [hG.dist_eq] at hs
    money only [hs.trans h, huv]
  exact (gap_triangle ..).trans ((add_le_add h1 h2).trans (by money only))

end Fine

lemma sizeBound {f : F L} {B : ℝ} (hL : total L = 1) (hB : 0 ≤ B)
    (hf : InCap (-B) B f) : size f ≤ 3 * B := by
  rw [size, ← anchor_zero]
  apply (dist_triangle f (anchor B) _).trans
  apply (add_le_add (dist_mono_right hf.1 hf.2) le_rfl).trans
  rw [dist_anchor, dist_anchor, rate_F, hL]
  money

namespace Canvas

variable {S : Canvas r L} {G : Key L r.copies → F J} {R : r.J → J} {B : ℝ}

local notation "G₁" => G ∘ diag r.copies

structure Scene (S : Canvas r L) (G : Key L r.copies → F J)
    (R : r.J → J) (z B : ℝ) : Prop where
  iso : IsoGaussPi G
  total : total L = 1
  fine j : Fine r j
  cover j t : ∃ y : F L, dist (S.sample j t) y ≤ Tiny r ∧
    cut ((G ∘ diag r.copies) y) (r.sigma j * r.thresh z) ≤ R j
  star : r.q / r.T ≤ r.pstar
  hz : exp |z| ≤ r.k
  B₁ : 1 ≤ B
  B₂ : B ≤ r.k

def price (r : Round b) (j : r.J) (z : ℝ) := r.a j 0 * exp (-z)
def fee (r : Round b) := (r.k : ℝ)⁻¹

attribute [local money_unfold] fee

namespace Scene
variable (h : Scene S G R z B)
include h

lemma price_lo (j : r.J) : r.q / (r.T : ℝ)^2 ≤ price r j z := by
  unfold price Round.a
  money only [h.star, h.hz]

lemma price_pos (j : r.J) : 0 < price r j z := by money only [h.price_lo j]

lemma sample_gap (j : r.J) :
    gap (S.sampledJoin G₁ j z) (R j) ≤ price r j z * fee r := by
  apply (gap_sup_sum ..).trans
  calc
    _ ≤ ∑ _t : Tag r, exp (-(r.T : ℝ)^3 / 10) :=
      Finset.sum_le_sum fun t _ => by
        obtain ⟨y, hxy, hy⟩ := h.cover j t
        apply (gap_anti_right _ hy).trans
        exact (h.fine j).gap_close (h.iso.diag r.copies_pos) h.hz (S.size_eq j t) hxy
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hp := h.price_lo j
      unfold Round.q at hp
      money only [hp, cardTag r]

lemma tilt_fee {f : F L} (hf : InCap (-B) B f) (j : r.J) :
    Fintype.card (Tag r) * exp (-(r.T : ℝ)^2 / 2 - z + size f ^ 2 / 2 - √r.T) ≤
      price r j z * fee r := by
  have hp := h.price_lo j
  unfold Round.q at hp
  have hs := sizeBound h.total (by money only [h.B₁]) hf
  have hex : -(r.T : ℝ)^2 / 2 - z + size f ^ 2 / 2 - √r.T ≤ -(r.T : ℝ)^2 / 2 - √r.T / 2 := by
    have : -z + size f ^ 2 / 2 ≤ √r.T / 2 := by money only [h.B₂, h.hz, hs, size_nonneg f]
    linarith
  apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hex) (Nat.cast_nonneg _)).trans
  rw [exp_sub]
  money only [hp, cardTag r]

variable (c : r.Cert j z) {f g w : F L}

lemma forecast_mem (hf : InCap (-B) B f) (l : c.Leaf) :
    S.forecast c l f ∈ Set.Icc (-B) B := by
  have hr : 0 < (r.copies : ℝ) := by money
  have ha := S.forecast_anchor c l hr (h.fine j).mean_pos
  have hm := S.forecast_mono c l hr (h.fine j).mean_pos
  exact ⟨(ha _).symm.trans_le (hm hf.1), (hm hf.2).trans_eq (ha _)⟩

lemma slack {u t : ℝ} (hu : u ∈ Set.Icc (-B) B) (ht : u + fee r ≤ t) (j : r.J) :
    r.T * r.mean j / r.sd j * u + √r.T ≤ r.lam j * t := by
  have h1 : (r.T * r.mean j / r.sd j - r.lam j) * u + √r.T ≤ r.lam j * fee r := by
    money only [(h.fine j).slope_le, hu, h.B₂]
  linarith only [h1, mul_le_mul_of_nonneg_left ht (r.lam_pos j).le]

lemma one (hf : InCap (-B) B f) (hle : f ≤ w) (t : ℝ) :
    (∑ l, (Set.Ioi (S.forecast c l w + fee r)).indicator (fun _ => c.prob l) t) ≤
      gap (R j) (cut (dil (r.lam j)⁻¹ ((G₁) f)) t) + 2 * (price r j z * fee r) := by
  rw [cut_dil (inv_pos.mpr (r.lam_pos j)), div_inv_eq_mul, mul_comm t]
  simp only [Set.indicator, Set.mem_Ioi, ← Finset.sum_filter]
  have hr : 0 < (r.copies : ℝ) := by money
  refine (S.sum_prob_le c hr (h.fine j).mean_pos h.iso f _ (by money)
    (h.fine j).sd_pos (r.lam j * t) (√r.T) ?_).trans ?_
  · intro l hl
    apply h.slack (h.forecast_mem c hf l)
    have hm := S.forecast_mono c l hr (h.fine j).mean_pos
    exact (add_le_add (hm hle) le_rfl).trans (Finset.mem_filter.mp hl).2.le
  · apply (add_le_add (gap_triangle _ (R j) _) (h.tilt_fee hf j)).trans
    apply (add_le_add (add_le_add (h.sample_gap j) le_rfl) le_rfl).trans
    rw [two_mul, add_comm (price _ _ _ * _), add_assoc]; exact le_rfl

end Scene

/-- Scalar integration and budget step.

`p`: mass of leaves; `a`: comparison price; `e`: planner error;
`d`: small fee; `u`: leaf forecasts; `x`: trace of joint test;
`f`: pointwise payoff (a lower bound for it supplied via the target
gap argument). There is no need to bound p from above.
-/
lemma integrate {ι : Type*} [Fintype ι] (p a e B d x : ℝ) (q u : ι → ℝ) (f : ℝ → ℝ)
    (ha : 0 ≤ a) (he : 0 ≤ e) (hB : 1 ≤ B) (hd : 0 ≤ d)
    (hx : -B ≤ x) (hq : ∀ i, 0 ≤ q i) (hu : ∀ i, -B ≤ u i)
    (hf : ∀ t, 0 ≤ f t) (hm : Monotone f) (hp : ∑ i, q i = p)
    (mass : a * (1 - e) ≤ p)
    (budget : ∑ i, q i * u i ≤ p * (x + 2 * B * e))
    (pointwise : ∀ t, ∑ i, (Set.Ioi (u i + d)).indicator (fun _ => q i) t ≤ f t + 2 * (a * d)) :
    a * (B - x - 2 * B * (2 * e + 3 * d)) ≤ ∫ t in -B..B, f t := by
  let w (i : ι) := (Set.Ioi (u i + d)).indicator (fun _ => q i)
  have hBB : -B ≤ B := by linarith
  have hw i : Monotone (w i) := by
    intro s t h
    simp only [w, Set.indicator, Set.mem_Ioi]
    split_ifs <;> linarith [hq i]
  let F := B - x - 2 * B * e - d
  have h : p * F ≤ (∫ t in -B..B, f t) + (B - -B) * (2 * (a * d)) := calc
    _ ≤ ∑ i, (q i * (B - d) - q i * u i) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp]
      dsimp [F]
      linarith only [budget]
    _ ≤ ∑ i, ∫ t in -B..B, w i t := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold w
      rw [intervalIntegral.integral_of_le hBB, setIntegral_indicator measurableSet_Ioi,
        setIntegral_const, Set.Ioc_inter_Ioi, max_eq_right (by linarith [hu i]),
        volume_real_Ioc, smul_eq_mul]
      exact le_trans (by ring_nf; exact le_rfl)
        (mul_le_mul_of_nonneg_right (le_max_left ..) (hq i))
    _ = ∫ t in -B..B, ∑ i, w i t :=
      (intervalIntegral.integral_finsetSum (fun i _ => (hw i).intervalIntegrable)).symm
    _ ≤ ∫ t in -B..B, (f t + 2 * (a * d)) := by
      have mon : Monotone (fun t => ∑ i, w i t) :=
        fun _ _ h => Finset.sum_le_sum fun i _ => hw i h
      exact intervalIntegral.integral_mono_on hBB mon.intervalIntegrable
        (hm.intervalIntegrable.add intervalIntegrable_const) (fun t _ => pointwise t)
    _ = _ := by
      rw [intervalIntegral.integral_add hm.intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
  have hB' : 0 ≤ B := by linarith
  have hBd : d ≤ B * d := by nlinarith
  have hBe := mul_nonneg hB' he
  rcases le_total F 0 with hF | hF
  · refine (mul_nonpos_of_nonneg_of_nonpos ha ?_).trans
      (intervalIntegral.integral_nonneg hBB fun t _ => hf t)
    unfold F at hF
    linarith only [hF, hBd, hBe, hd]
  · have hF' : B - x - 2 * B * (2 * e + 3 * d) + 4 * B * d ≤ (1 - e) * F := by
      have h₁ : F ≤ 2 * B := by unfold F; linarith
      have h₂ := mul_le_mul_of_nonneg_left h₁ he
      unfold F at h₂ ⊢
      linarith only [h₂, hBd, hd]
    linarith only [mul_le_mul_of_nonneg_left hF' ha, mul_le_mul_of_nonneg_right mass hF, h]

lemma Scene.local_estimate (h : Scene S G R z B) (f g : F L)
    (hf : InCap (-B) B f) (hg : InCap (-B) B g)
    (c : r.Cert j z) {e : ℝ} (he : 0 ≤ e)
    (mass : price r j z * (1 - e) ≤ c.p)
    (budget : ∑ l, c.prob l * S.forecast c l (f ⊔ g) ≤
      c.p * (len (f ⊔ g) + 2 * B * e)) :
    price r j z * (B - len (f ⊔ g) - 2 * B * (2 * e + 3 * fee r)) ≤
      ∫ t in -B..B,
        len (R j) -
          max (len (R j ⊓ cut (dil (r.lam j)⁻¹ ((G₁) f)) t))
            (len (R j ⊓ cut (dil (r.lam j)⁻¹ ((G₁) g)) t)) := by
  have hw : InCap (-B) B (f ⊔ g) := ⟨hf.1.trans le_sup_left, sup_le hf.2 hg.2⟩
  have eq (a b c : ℝ) : a - max b c = min (a - b) (a - c) := by money only
  simp only [eq, ← gap_eq]
  refine integrate c.p _ _ _ _ _ c.prob (fun l => S.forecast c l (f ⊔ g)) _
    (h.price_pos j).le he h.B₁ (by money) ?_ c.prob_nonneg
    (fun l => (h.forecast_mem c hw l).1)
    (fun _ => le_min (gap_nonneg ..) (gap_nonneg ..)) ?_ rfl mass budget ?_
  · simpa [len_anchor, rate_F, h.total] using len_mono hw.1
  · intro s t hst
    exact min_le_min (gap_anti_right _ (antitone_cut _ hst))
      (gap_anti_right _ (antitone_cut _ hst))
  · intro t
    rw [← min_add_add_right]
    exact le_min (h.one c hf le_sup_left _) (h.one c hg le_sup_right _)

/-- Integrated finite search bound, with scale-averaged error. -/
lemma estimate [Round.Planner] (h : Scene S G R z B) (f g : F L)
    (hf : InCap (-B) B f) (hg : InCap (-B) B g) :
    ∃ err : r.J → ℝ,
      (∀ j, 0 ≤ err j) ∧ (𝔼 j, err j) ≤ (r.k : ℝ) ^ (-0.09 : ℝ) ∧
      ∀ j, r.a j 0 * exp (-z) * (B - len (f ⊔ g) - 2 * B * err j) ≤
        ∫ t in -B..B,
          len (R j) -
            max (len (R j ⊓ cut (dil (r.lam j)⁻¹ ((G₁) f)) t))
              (len (R j ⊓ cut (dil (r.lam j)⁻¹ ((G₁) g)) t)) := by
  let w := dil (2 * B)⁻¹ (shift (f ⊔ g) B)
  have hB : 0 < 2 * B := by linarith [h.B₁]
  have hi : 0 ≤ (2 * B)⁻¹ := (inv_pos.mpr hB).le
  have hw₀ : 0 ≤ w := by
    have hw := dil_mono (2 * B)⁻¹ (shift_mono B (hf.1.trans
      (show f ≤ f ⊔ g from le_sup_left)))
    simpa [shift_anchor, w] using hw
  have hw₁ : w ≤ anchor 1 := by
    have hw := dil_mono (2 * B)⁻¹ (shift_mono B (sup_le hf.2 hg.2))
    simpa only [shift_anchor, dil_anchor hi, ← two_mul, inv_mul_cancel₀ hB.ne'] using hw
  obtain ⟨credit, root, rate⟩ := S.credit w hw₀ hw₁
  obtain ⟨e, eavg, cert⟩ :=
    Round.Planner.plan r (fun j => (h.fine j).moments) credit z h.hz
  refine ⟨fun j => 2 * e j + 3 * fee r, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨c, hc⟩ := cert j
    money only [hc.nonneg]
  · rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
    money only [eavg]
  intro j
  obtain ⟨c, hc⟩ := cert j
  apply h.local_estimate f g hf hg c hc.nonneg hc.mass
  have ht l : S.forecast c l (f ⊔ g) = 2 * B * c.Q credit l - B := by
    rw [← S.forecast_eq c l rate, forecast_dil _ _ _ _ hi, mul_inv_cancel_left₀ hB.ne',
      forecast_shift _ _ _ (by money) (h.fine j).mean_pos, add_sub_cancel_right]
  simp only [ht, mul_sub (c.prob _), mul_left_comm (c.prob _) (2 * B),
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Round.Cert.p]
  have hm : 2 * B * credit.root = len (f ⊔ g) + B := by
    rw [root, len_dil hi, mul_inv_cancel_left₀ hB.ne', len_shift, rate_F, h.total, one_mul]
  linarith only [mul_le_mul_of_nonneg_left hc.budget hB.le, congrArg (c.p * ·) hm]

end Canvas

end OAI.NumberTheory.BSD.C04.G.Search
