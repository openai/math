module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout.Fit

/-!
Stability of the Padé fit away from the poles. First the small
weighted values of q on exact poles (cf. de Montessus calculation),
then uniform convergence via the tail identity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout

open Set Metric Filter
open scoped Topology

open Hankel Polynomial Matrix

variable {d : ℕ}

/-- A full set of roots. -/
lemma full_roots {q : ℂ[X]} (hq : q.Monic) (hd : q.natDegree = d)
    {a : Fin d → ℂ} (ha : Function.Injective a) (e : ∀ i, q.eval (a i) = 0) :
    q = ∏ i, (X - C (a i)) := by
  let s := Finset.univ.map (Function.Embedding.mk a ha)
  have hs : s.val ≤ q.roots := by
    rw [Multiset.le_iff_subset s.nodup]
    intro z hz
    have : z ∈ s := hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp this
    exact (mem_roots hq.ne_zero).mpr (e i)
  have hc : s.val.card = q.natDegree := by
    change s.card = _
    simp [s,hd]
  have he := Multiset.eq_of_le_of_card_le hs (hc.symm ▸ card_roots' q)
  rw [he] at hc
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hq hc, ← he]
  change ∏ x ∈ s, (X - C x) = _
  simp [s]

def fit (d : ℕ) (Y : ℕ → ℂ) (z : ℂ) :=
  (topPoly d Y).eval z / (botPoly d Y).eval z

open scoped Matrix.Norms.Frobenius

variable {n : ℕ} {ν : ℕ → ℂ} {e B : ℝ} {m l : Fin d → ℂ}

private lemma solved_bound (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0)
    {C E : ℝ} (hC : ‖A⁻¹‖ ≤ C) (hE : 0 ≤ E) (x : Fin d → ℂ)
    (hx : ∀ i, ‖∑ j, A i j * x j‖ ≤ E)
    (i : Fin d) (hd : (d:ℝ) ≤ B) :
    ‖x i‖ ≤ B * (C * E) := by
  have he : A⁻¹ *ᵥ (A *ᵥ x) = x := by
    rw [mulVec_mulVec,A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hA),one_mulVec]
  have hC0 := (norm_nonneg _).trans hC
  rw [← he]
  unfold mulVec dotProduct
  apply (norm_sum_le_of_le _ ?_ (n := fun _ => C*E)).trans
  · simpa using mul_le_mul_of_nonneg_right hd (mul_nonneg hC0 hE)
  · intro j _
    rw [norm_mul]
    exact mul_le_mul ((entry_bound ..).trans hC) (hx j) (norm_nonneg _) hC0

private lemma true_den_bound (H : Regular m l B) (k : ℕ) (hk : k ≤ d) :
    ‖den d (seq m l) k‖ ≤ B^3 := by
  have hB : 1 ≤ B := by linarith [H.big]
  rcases hk.eq_or_lt with rfl|hk
  · simpa [den] using one_le_pow₀ (n := 3) hB
  rw [show B^3 = B*(B*B) by ring]
  refine solved_bound _ (det_vandermonde_ne_zero_iff.mpr H.inj) H.condition
    (by linarith) (fun j => den d (seq m l) j.val) ?_ ⟨k,hk⟩ H.degree
  intro i
  have he := exact_roots H.nz H.inj i
  rw [botPoly_sum,eval_add,eval_pack,eval_pow,eval_X,← eq_neg_iff_add_eq_zero] at he
  simp_rw [vandermonde_apply, mul_comm (l i ^ _)]
  rw [cut, ← Fin.sum_univ_eq_sum_range] at he
  rw [he,norm_neg,norm_pow]
  exact H.site _

private lemma budget_sum {ι : Type} {s : Finset ι} {f : ι → ℂ} {C R : ℝ}
    (hc : (s.card:ℝ) ≤ B) (hC : 0 ≤ C) (hR : B*C ≤ R)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ R := by
  refine (norm_sum_le_of_le _ hf).trans (le_trans ?_ hR)
  simpa using mul_le_mul_of_nonneg_right hc hC

private lemma low_diff (H : Sample n ν m l B e) {C : ℝ} (hC : 0 ≤ C)
    (q : ℕ → ℂ) (hq : ∀ k ≤ d, ‖q k‖ ≤ C) (i : Fin d) :
    ‖low d q ν i.val - low d q (seq m l) i.val‖ ≤ B*(C*e) := by
  rw [← low_sub,low]
  refine budget_sum (by simpa using H.width) (mul_nonneg hC H.nn) le_rfl ?_
  intro k hk
  rw [Finset.mem_range] at hk
  rw [norm_mul]
  exact mul_le_mul (hq k (by omega)) (H.approx _ (by have := H.room; omega))
    (norm_nonneg _) hC

namespace Sample

lemma den_diff (H : Sample n ν m l B e) (k : ℕ) (hk : k ≤ d) :
    ‖den d (seq m l) k - den d ν k‖ ≤ B^10*e := by
  have hB : 0 ≤ B := by linarith [H.big]
  have he := H.nn
  rcases hk.eq_or_lt with rfl|hk
  · simp [den]
    positivity
  rw [show B^10*e = B*(B^5*(B*(B^3*e))) by ring]
  refine solved_bound _ H.minor_bound.1 H.minor_bound.2 (by positivity)
    (fun j => den d (seq m l) j.val - den d ν j.val) ?_ ⟨k,hk⟩ H.degree
  intro i
  have ht := low_diff H (by positivity) _ (true_den_bound H.toRegular) i
  rw [low_zero (minor_ne H.nz H.inj),sub_zero] at ht
  refine le_trans (le_of_eq (congrArg norm ?_)) ht
  calc
    _ = low d (den d (seq m l)) ν i.val - low d (den d ν) ν i.val := by
      rw [low,low,← Finset.sum_sub_distrib,Finset.sum_range_succ]
      simp only [den,ite_true,sub_self,add_zero, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm,sub_mul]
      rfl
    _ = _ := by rw [low_zero H.minor_bound.1,sub_zero]

lemma den_bound (H : Sample n ν m l B e) (k : ℕ) (hk : k ≤ d) :
    ‖den d ν k‖ ≤ B^4 := by
  have hB : 1 ≤ B := by linarith [H.big]
  apply (norm_le_norm_sub_add _ (den d (seq m l) k)).trans
  rw [norm_sub_rev]
  have he : B^10*e ≤ 1 := by
    refine le_trans ?_ H.precise.le
    refine mul_le_mul_of_nonneg_right ?_ H.nn
    rw [show 10 = 5*2 from rfl,pow_mul]
    gcongr
    exact H.plenty (by decide)
  apply (add_le_add ((H.den_diff k hk).trans he) (true_den_bound H.toRegular k hk)).trans
  rw [pow_succ B 3]
  nlinarith [H.big,one_le_pow₀ (n := 3) hB]

lemma weights (H : Sample n ν m l B e) (i : Fin d) :
    ‖m i * cut (d+1) (den d ν) (l i)‖ ≤ B^7*e := by
  have hB : 0 ≤ B := by linarith [H.big]
  have he := H.nn
  rw [weight_vandermonde m H.inj]
  refine budget_sum (B := B) (C := B*(B*(B^4*e))) (by simpa using H.degree)
    (by positivity) (le_of_eq (by ring)) ?_
  intro j _
  have ht := low_diff H (by positivity) _ H.den_bound j
  rw [low_zero H.minor_bound.1,zero_sub,norm_neg] at ht
  rw [norm_mul]
  refine mul_le_mul ((entry_bound ..).trans ?_) ht (norm_nonneg _) hB
  rw [← transpose_nonsing_inv,frobenius_norm_transpose]
  exact H.condition

private lemma residual (H : Sample n ν m l B e) (j : ℕ) (hj : j < d) :
    ‖high d (den d ν) (seq m l) j - num d ν j‖ ≤ B^5*e := by
  have hB : 0 ≤ B := by linarith [H.big]
  have he := H.nn
  rw [norm_sub_rev,num,← high_sub,high]
  refine budget_sum (B := B) (C := B^4*e) (by simpa using H.width)
    (by positivity) (le_of_eq (by ring)) ?_
  intro k hk
  rw [Finset.mem_range] at hk
  split
  · rw [norm_mul]
    exact mul_le_mul (H.den_bound k (by omega)) (H.approx _ (by have := H.room; omega))
      (norm_nonneg _) (by positivity)
  · rw [norm_zero]; positivity

variable {z : ℂ} {δ : ℝ}

private lemma cut_diff (H : Sample n ν m l B e) (hz : ‖z‖^d ≤ B)
    (q p : ℕ → ℂ) {k : ℕ} (hk : k ≤ d+1) (r : ℕ)
    (h : ∀ j < k, ‖q j - p j‖ ≤ B^r*e) :
    ‖cut k q z - cut k p z‖ ≤ B^(r+2)*e := by
  have hB : 1 ≤ B := by linarith [H.big]
  have he := H.nn
  simp only [cut, ← Finset.sum_sub_distrib, ← sub_mul]
  refine budget_sum (B := B) (C := B^r*e*B) ?_ (by positivity) (le_of_eq (by ring)) ?_
  · rw [Finset.card_range]; exact le_trans (by exact_mod_cast hk) H.width
  intro j hj
  rw [Finset.mem_range] at hj
  rw [norm_mul,norm_pow]
  refine mul_le_mul (h _ hj) ?_ (by positivity) (by positivity)
  rcases le_total 1 ‖z‖ with h1|h1
  · exact (pow_le_pow_right₀ h1 (by omega)).trans hz
  exact (pow_le_one₀ (norm_nonneg _) h1).trans hB

lemma away (H : Sample n ν m l B e) (hz : ‖z‖^d ≤ B) (hδ : 0 < δ)
    (hsep : ∀ i, δ ≤ ‖z - l i‖) (hf : B^13*e ≤ δ^d) :
    δ^d ≤ 2 * ‖(botPoly d ν).eval z‖ := by
  have ht : δ^d ≤ ‖(botPoly d (seq m l)).eval z‖ := by
    rw [full_roots (botPoly_monic ..) (botPoly_degree ..) H.inj (exact_roots H.nz H.inj)]
    rw [eval_prod,norm_prod]
    simp only [eval_sub,eval_X,eval_C]
    simpa using (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => hδ.le)
      (fun i _ => hsep i))
  have hc := ht.trans (norm_le_norm_sub_add _ ((botPoly d ν).eval z))
  have hg : 2 * ‖(botPoly d (seq m l)).eval z - (botPoly d ν).eval z‖ ≤ δ^d := by
    refine le_trans ?_ hf
    simp only [botPoly,eval_pack]
    rw [pow_succ' B 12, mul_assoc]
    exact mul_le_mul H.big (cut_diff H hz _ _ le_rfl 10
      (fun j hj => H.den_diff _ (by omega))) (norm_nonneg _) (by linarith [H.big])
  linarith

lemma accuracy (H : Sample n ν m l B e) (hz : ‖z‖^d ≤ B)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hsep : ∀ i, δ ≤ ‖z - l i‖)
    (hf : B^13*e ≤ δ^d) :
    (botPoly d ν).eval z ≠ 0 ∧
      ‖fit d ν z - principal m l z‖ * δ^(d+1) ≤ B^13*e := by
  have hB : 1 ≤ B := by linarith [H.big]
  have he := H.nn
  have hd := H.away hz hδ hsep hf
  have hd0 : (botPoly d ν).eval z ≠ 0 := norm_pos_iff.mp
    (by linarith only [hd,pow_pos hδ d])
  refine ⟨hd0,?_⟩
  let Q := (botPoly d ν).eval z
  let P := (topPoly d ν).eval z
  let P' := cut d (high d (den d ν) (seq m l)) z
  have hres : ‖P'-P‖ ≤ B^7*e := by
    rw [show P = cut d (num d ν) z from eval_pack ..]
    exact cut_diff H hz _ _ (by omega) 5 (residual H)
  have hrat : ‖Q*principal m l z - P'‖ ≤ (B^8*e)/δ := by
    dsimp only [Q, P', botPoly]
    rw [eval_pack,rational_error m _ z (fun i => sub_ne_zero.mp
      (norm_pos_iff.mp (hδ.trans_le (hsep i))))]
    refine budget_sum (B := B) (C := (B^7*e)/δ) (by simpa using H.degree)
      (by positivity) (le_of_eq (by ring)) ?_
    intro i _
    rw [norm_div]
    exact div_le_div₀ (by positivity) (H.weights i) hδ (hsep _)
  rw [norm_sub_rev,pow_succ]
  calc
    _ ≤ ‖principal m l z - P/Q‖ * ((2 * ‖Q‖) * δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hδ.le) (norm_nonneg _)
    _ = 2 * (‖Q*(principal m l z - P/Q)‖ * δ) := by rw [norm_mul]; ring
    _ ≤ 2 * (B^8*e + B^8*e) := by
      rw [mul_sub,mul_div_cancel₀ P hd0]
      gcongr 1
      apply (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ P' _) hδ.le).trans
      rw [add_mul]
      refine add_le_add ((le_div_iff₀ hδ).mp hrat) ?_
      apply (mul_le_mul hres hδ' hδ.le (by positivity)).trans
      rw [mul_one]
      gcongr; decide
    _ ≤ _ := by
      rw [show 2 * (B^8*e + B^8*e) = 4 * B^8 * e by ring,
        show 13 = 5+8 from rfl,pow_add]
      have : 4 ≤ B^5 := le_trans (by norm_num : (4:ℝ) ≤ 2^5)
        (pow_le_pow_left₀ (by norm_num) H.big _)
      gcongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout.Sample
