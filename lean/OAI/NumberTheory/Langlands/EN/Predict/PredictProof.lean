module

public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.EN.Predict.PredictWords
import OAI.NumberTheory.Langlands.EN.Predict.PredictMask
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.FinLaw.MutualInfo
import Mathlib.Tactic.LinearCombination

/-!
# Reading estimates via the codes

Use a *single* near-joint code, predicting each word with exponentially
low error. The sparse shift bound gives high pairings for these predictions.
Test pairing against combinations in the cone to obtain the distances
(including the sharp one) and the mutual information lower bound. For
the upper bound use also the binning code.
-/

namespace OAI.NumberTheory.Langlands.EN.Predict

open Lab FinLaw _root_.Filter Topology

lemma cone_test {X : Type} [MetricSpace X] [Zero X] [CAT0Cone X]
    (x y z : X) {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    2*t*(a*pairing x z + b*pairing y z) ≤
      a^2*pairing x x + b^2*pairing y y + 2*a*b*pairing x y + t^2*pairing z z := by
  have h := pairing_coneAdd_ge (dilate a x) (dilate b y) z
  rw [pairing_dilate _ _ ha, pairing_dilate _ _ hb] at h
  have d := sq_nonneg (dist (coneAdd (dilate a x) (dilate b y)) (dilate t z))
  rw [dist_sq_eq, ← pairing_self, ← pairing_self, pairing_coneAdd_self] at d
  simp only [pairing_dilate _ _ ha, pairing_dilate _ _ hb, pairing_dilate _ _ ht,
    pairing_dilate_right _ _ ha, pairing_dilate_right _ _ hb, pairing_dilate_right _ _ ht] at d
  linear_combination d + 2*t*h

lemma by_repetition {u v : ℝ} (c : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, u*n ≤ v*n + c) : u ≤ v := by
  have : u-v ≤ 0 := by
    refine ge_of_tendsto ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop) ?_
    filter_upwards [h, eventually_gt_atTop 0] with n hn hn'
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  exact sub_nonpos.mp this

variable {G : Geo finiteKit} [IsCone G] {w : ℝ} (hw : HasRate G w)
variable {A B C : Lab finiteKit}

include hw

omit [IsCone G] in
lemma diagonal (p : Piece A B) : pairing (tag G p) (tag G p) = w * sp B := by
  rw [pairing_self, hw.dist_tag_zero_sq]

lemma reliable_pair {γ : ℝ} (hγ : 0 < γ) (K : ℝ) :
    ∃ c : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (A B C : Lab finiteKit)
      (p : Piece A B) (q : Piece A C),
      sp C ≤ K*n → Reliable p q (Real.exp (-γ*n)) →
      w * sp C ≤ pairing (tag G q) (tag G p) + c := by
  obtain ⟨c,h⟩ := exp_predict G hγ K
  use c
  filter_upwards [h] with n hn A B C p q hC hr
  obtain ⟨f,hf⟩ := hr
  rw [pairing_comm, sp, ← hw]
  exact hn A B C p q f (by rw [← exp_sp]; exact Real.exp_le_exp.mpr hC) hf

variable (p : Piece A B) (q : Piece A C)

lemma code_test {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    2*t*(a*(w*sp B) + b*(w*sp C)) ≤
      a^2*(w*sp B) + b^2*(w*sp C) + 2*a*b*pairing (tag G p) (tag G q)
        + t^2*(w*joint p q) := by
  have idt : Tendsto (fun c => c) (𝓝[>] (joint p q)) (𝓝 (joint p q)) := nhdsWithin_le_nhds
  refine ge_of_tendsto (tendsto_const_nhds.add ((idt.const_mul w).const_mul (t^2))) ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  obtain ⟨γ,hγ,h⟩ := joint_code p q hc
  obtain ⟨u,hu⟩ := reliable_pair hw hγ (sp B)
  obtain ⟨v,hv⟩ := reliable_pair hw hγ (sp C)
  apply by_repetition (2*t*(a*u+b*v))
  filter_upwards [h, hu, hv] with n hn hun hvn
  obtain ⟨D,z,hD,hp,hq⟩ := hn
  have hx := hun _ _ _ z _ (sp_word B n).le hp
  have hy := hvn _ _ _ z _ (sp_word C n).le hq
  have e := cone_test (tag G (padded p n D)) (tag G (padded q n D)) (tag G z) ha hb ht
  rw [diagonal hw, diagonal hw, diagonal hw, padded_pairing, sp_word, sp_word] at e
  rw [sp_word] at hx hy
  have := hw.nonneg
  linear_combination e + 2*t*a*hx + 2*t*b*hy + t^2*w*hD

omit hw in
lemma mi_def : (unif A).mutualInfo p q = sp B + sp C - joint p q := by
  rw [FinLaw.mutualInfo, entropy, entropy]

omit hw in
lemma joint_lb : sp C ≤ joint p q := by
  have h := condEntropy_nonneg (unif A) p q
  rw [FinLaw.condEntropy, entropy] at h
  exact sub_nonneg.mp h

lemma mi_lower :
    w * (unif A).mutualInfo p q / 2 ≤ pairing (tag G p) (tag G q) := by
  rw [mi_def]
  linarith [code_test hw p q zero_le_one zero_le_one zero_le_one]

lemma pair_nonneg : 0 ≤ pairing (tag G p) (tag G q) :=
  (mi_lower hw p q).trans' (div_nonneg
    (mul_nonneg hw.nonneg (mutualInfo_nonneg ..)) (by norm_num))

omit [IsCone G] in
lemma dist_sq : dist (tag G p) (tag G q) ^ 2 =
    w*sp B + w*sp C - 2*pairing (tag G p) (tag G q) := by
  rw [dist_sq_eq, ← pairing_self, ← pairing_self, diagonal hw, diagonal hw]

lemma sharp (he : Nat.card B = Nat.card C) :
    dist (tag G p) (tag G q) ^ 2 ≤
      w * (4 * sp B * (joint p q - sp B) / joint p q) := by
  have he' : sp C = sp B := by rw [sp, sp, he]
  rw [dist_sq hw, he']
  have h0 := sp_nonneg B
  have hc : sp B ≤ joint p q := he' ▸ joint_lb p q
  rcases (h0.trans hc).eq_or_lt with hz|hz
  · rw [show sp B = 0 by linarith, ← hz, div_zero]
    linarith [pair_nonneg hw p q]
  · have h := code_test hw p q (half_pos hz).le (half_pos hz).le h0
    rw [he'] at h
    rw [← mul_div_assoc, le_div_iff₀ hz]
    apply (mul_le_mul_iff_right₀ hz).mp
    linear_combination 4*h

lemma mask_sharp [AddCommGroup C] (f : B → C) :
    let e := (unif A).entropy (fun x => q x - f (p x))
    w * (sp C - 2*sp C*e / (sp C+e)) ≤ pairing (tag G p) (tag G q) := by
  intro e
  obtain ⟨x,y,hxy,h⟩ := mask_pair G p q f
  refine le_trans ?_ h
  change joint x y = sp C + e at hxy
  have hs := sharp hw x y rfl
  rw [dist_sq hw, hxy] at hs
  linear_combination hs / 2

lemma mask_simple [AddCommGroup C] (f : B → C) :
    w * (sp C - 2 * (unif A).entropy (fun x => q x - f (p x))) ≤
      pairing (tag G p) (tag G q) := by
  refine le_trans ?_ (mask_sharp hw p q f)
  refine mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ?_) hw.nonneg
  let e := (unif A).entropy (fun x => q x - f (p x))
  have he : 0 ≤ e := entropy_nonneg ..
  change 2 * sp C * e / (sp C+e) ≤ 2*e
  rcases (add_nonneg (sp_nonneg C) he).eq_or_lt with h|h
  · rw [← h, div_zero]; positivity
  · rw [div_le_iff₀ h]; nlinarith

omit hw in
lemma cross_bound {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ a b : ℝ, 0 < a → 0 < b → 2*a*b*d ≤ a^2*x^2+b^2*y^2) :
    d ≤ x*y := by
  have tend (c : ℝ) : Tendsto (fun t => c+t) (𝓝[>] 0) (𝓝 c) := by
    have : Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using this.const_add c
  refine ge_of_tendsto ((tend x).mul (tend y)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  apply (mul_le_mul_iff_right₀ (show 0 < 2*(y+t)*(x+t) by positivity)).mp
  calc
    _ ≤ _ := h _ _ (by positivity) (by positivity)
    _ ≤ (y+t)^2*(x+t)^2 + (x+t)^2*(y+t)^2 := by
      gcongr <;> linarith
    _ = _ := by ring

lemma cond_bound :
    dist (tag G p) (tag G q) ≤ √(w * (unif A).condEntropy p q) +
      √(w * (unif A).condEntropy q p) := by
  let x := √(w * (unif A).condEntropy q p)
  let y := √(w * (unif A).condEntropy p q)
  have hx : x^2 = w*(joint p q - sp B) := by
    rw [Real.sq_sqrt (mul_nonneg hw.nonneg (condEntropy_nonneg ..)),
      condEntropy, entropy_pair_comm, entropy]
  have hy : y^2 = w*(joint p q - sp C) := by
    rw [Real.sq_sqrt (mul_nonneg hw.nonneg (condEntropy_nonneg ..)), condEntropy, entropy]
  let d := w*(sp B + sp C - joint p q) - pairing (tag G p) (tag G q)
  have h : d ≤ x*y := by
    refine cross_bound (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_
    intro a b ha hb
    rw [hx,hy]
    unfold d
    linear_combination code_test hw p q ha.le hb.le (add_pos ha hb).le
  refine le_of_sq_le_sq ?_ (by positivity)
  change _ ≤ (y+x)^2
  rw [dist_sq hw, add_sq, hx, hy]
  unfold d at h
  linarith

lemma pair_cap :
    pairing (tag G q) (tag G p) ≤ w * sp B := by
  have h := pairing_coneAdd_ge (tag G q) (tag G q.compl) (tag G p)
  rw [coneAdd_tag_compl] at h
  have e : pairing (anchor G A 1) (tag G p) = w * sp B := by
    rw [pairing_comm, pairing_anchor, lon_tag, one_mul, hw]
  exact (le_add_of_nonneg_right (pair_nonneg hw q.compl p)).trans (h.trans_eq e)

lemma pair_indep_cap {D : Lab finiteKit} (z : Piece A D)
    (h : (unif A).Indep q z) :
    pairing (tag G p) (tag G q) + pairing (tag G z) (tag G p) ≤ w * sp B := by
  rw [pairing_comm]
  refine (pairing_coneAdd_ge ..).trans ?_
  rw [coneAdd_tag_of_indep _ _ _ h]
  exact pair_cap hw p _

lemma bin_test {a : ℝ} (ha : 0 ≤ a) (ha' : a < joint p q - sp C) :
    pairing (tag G p) (tag G q) + w*a ≤ w * sp B := by
  obtain ⟨γ,hγ,h⟩ := independent_bin p q ha (by linarith)
  obtain ⟨c,hc⟩ := reliable_pair hw hγ (joint p q)
  apply by_repetition c
  filter_upwards [h, hc] with n hn hcn
  obtain ⟨D, z, ⟨hl,hu⟩, hi, hr⟩ := hn
  have hp := hcn _ _ _ _ z hu hr
  have hi' := pair_indep_cap hw (padded p n D) _ z hi
  rw [padded_pairing, sp_word] at hi'
  linarith [mul_le_mul_of_nonneg_left hl hw.nonneg]

lemma mi_upper : pairing (tag G p) (tag G q) ≤ w * (unif A).mutualInfo p q := by
  rw [mi_def, show sp B + sp C - joint p q = sp B - (joint p q - sp C) by ring,
    mul_sub, le_sub_iff_add_le]
  rcases (sub_nonneg.mpr (joint_lb p q)).eq_or_lt with h|h
  · rw [← h, mul_zero, add_zero, pairing_comm]
    exact pair_cap hw p q
  · have : Tendsto (fun t => t) (𝓝[<] (joint p q - sp C)) (𝓝 _) :=
      nhdsWithin_le_nhds
    refine le_of_tendsto ((this.const_mul w).const_add _) ?_
    filter_upwards [Ioo_mem_nhdsLT h] with a ha
    exact bin_test hw p q ha.1.le ha.2

omit hw

public theorem prediction : PredictionResults where
  dist_tag_sq_le h := sharp h
  predict_tag_sharp h := fun p q f => mask_sharp h p q f
  predict_tag h := fun p q f => mask_simple h p q f
  pairing_tag_nonneg h := pair_nonneg h

public theorem reading_comparison : ReadingComparisonResults where
  dist_tag_le h := cond_bound h
  le_pairing_tag h := mi_lower h

public theorem information_bound : InformationBoundResults where
  pairing_tag_le h := mi_upper h

end OAI.NumberTheory.Langlands.EN.Predict
