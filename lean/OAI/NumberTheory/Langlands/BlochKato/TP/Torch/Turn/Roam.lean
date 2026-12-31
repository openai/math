module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Deep

/-!
# Complex evaluations for the archimedean lock
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial

variable {μ : Type}

def roam (σ : Emb) (z : μ → ℂ) : Poly μ →+* ℂ := eval₂Hom σ z

lemma roam_C (σ : Emb) (z : μ → ℂ) (a : K) : roam σ z (C a) = σ a := by simp [roam]
lemma roam_X (σ : Emb) (z : μ → ℂ) (i : μ) : roam σ z (X i) = z i := by simp [roam]

def liftPt (σ : Emb) (x : μ → K) (i : μ) := σ (x i)

lemma roam_lift (σ : Emb) (x : μ → K) (f : Poly μ) :
    roam σ (liftPt σ x) f = σ (eval x f) := by
  have : roam σ (liftPt σ x) = σ.comp (eval x) := by
    ext <;> simp [roam_C,roam_X,liftPt]
  exact DFunLike.congr_fun this f

lemma roam_focus (σ : Emb) (x : μ → K) (z : μ → ℂ) (f : Poly μ) :
    roam σ z (focus x f) = roam σ (liftPt σ x + z) f := by
  have : (roam σ z).comp (focus x).toRingHom = roam σ (liftPt σ x + z) := by
    ext <;> simp [focus_X,liftPt,roam_C,roam_X,add_comm]
  exact DFunLike.congr_fun this f

variable [Fintype μ]

def phase (e : μ →₀ ℕ) (z : μ → ℂ) := ∏ i, z i ^ e i

def len (e : μ →₀ ℕ) := ∑ i, e i

lemma phase_mul (e : μ →₀ ℕ) (z w : μ → ℂ) : phase e (z*w) = phase e z * phase e w := by
  simp [phase,mul_pow,Finset.prod_mul_distrib]

lemma phase_const (e : μ →₀ ℕ) (r : ℂ) : phase e (fun _ => r) = r ^ len e := by
  rw [phase,len,Finset.prod_pow_eq_pow_sum]

lemma phase_smul (e : μ →₀ ℕ) (r : ℂ) (z : μ → ℂ) :
    phase e (r • z) = r ^ len e * phase e z := by
  change phase e ((fun _ => r)*z) = _
  rw [phase_mul,phase_const]

lemma roam_sum (σ : Emb) (z : μ → ℂ) (f : Poly μ) :
    roam σ z f = ∑ e ∈ f.support, σ (f.coeff e) * phase e z := by
  conv_lhs => rw [f.as_sum,map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,roam_C,map_prod,phase]
  simp_rw [map_pow,roam_X]

lemma roam_cont (σ : Emb) (f : Poly μ) : Continuous (fun z => roam σ z f) := by
  simp_rw [roam_sum,phase]
  fun_prop

lemma roam_unit (σ : Emb) {z : μ → ℂ} (hz : ‖z‖ ≤ 1) (f : Poly μ) :
    ‖roam σ z f‖ ≤ mass f σ := by
  rw [roam_sum,mass]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [phase,norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans hz))

lemma phase_unit (e : μ →₀ ℕ) {w : μ → ℂ} (hw : ∀ i, ‖w i‖ = 1) :
    ‖phase e w‖ = 1 := by simp [phase,norm_prod,hw]

lemma phase_separate {e d : μ →₀ ℕ} (h : e ≠ d) :
    ∃ w : μ → ℂ, (∀ i, ‖w i‖ = 1) ∧ phase e w + phase d w = 0 := by
  classical
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp h
  have ex (m n : ℕ) (lt : m < n) :
      ∃ x : ℂ, ‖x‖ = 1 ∧ x^m + x^n = 0 := by
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-1:ℂ) (Nat.sub_pos_of_lt lt)
    refine ⟨x,(pow_left_inj₀ (norm_nonneg _) zero_le_one
      (Nat.sub_pos_of_lt lt).ne').mp (by rw [← norm_pow,hx]; simp),?_⟩
    have : x^m * x^(n-m) = x^n := by rw [← pow_add,Nat.add_sub_of_le lt.le]
    rw [← this,hx]; ring
  obtain ⟨x,hx,eq⟩ : ∃ x : ℂ, ‖x‖ = 1 ∧ x^e i + x^d i = 0 := by
    rcases hi.lt_or_gt with l|l
    · exact ex _ _ l
    · obtain ⟨x,hx,eq⟩ := ex _ _ l
      exact ⟨x,hx,by rwa [add_comm]⟩
  let w := Function.update (1 : μ → ℂ) i x
  have ph k : phase k w = x^k i := by
    rw [phase,Fintype.prod_eq_single i]
    · simp [w]
    · intro j hj; simp [w,hj]
  exact ⟨w,fun j => by by_cases h : j = i <;> simp [w,h,hx],by rwa [ph,ph]⟩

/-- Sup norm detects an individual character coefficient: kill one
other character at a time by averaging with a rotation. -/
lemma phase_bound {R : ℝ} (hR : 0 ≤ R)
    {s : Finset (μ →₀ ℕ)} {e : μ →₀ ℕ} (he : e ∈ s) (a : (μ →₀ ℕ) → ℂ) {B : ℝ}
    (h : ∀ z : μ → ℂ, ‖z‖ ≤ R → ‖∑ i ∈ s, a i * phase i z‖ ≤ B) :
    ‖a e‖ * R ^ len e ≤ B := by
  classical
  induction s using Finset.strongInductionOn generalizing a B with
  | _ s ih =>
    by_cases only : ∀ i ∈ s, i = e
    · have sing : s = {e} := Finset.eq_singleton_iff_unique_mem.mpr ⟨he,only⟩
      obtain rfl := sing
      simpa [phase_const,Complex.norm_real,abs_of_nonneg hR] using
        h (fun _ => R) ((pi_norm_le_iff_of_nonneg hR).mpr (by simp [abs_of_nonneg hR]))
    push Not at only
    obtain ⟨d,hd,ne⟩ := only
    obtain ⟨w,hw,eq⟩ := phase_separate ne.symm
    let b i := (phase e w + phase i w) * a i
    have zero : b d = 0 := by simp [b,eq]
    suffices hb : ‖b e‖ * R ^ len e ≤ B+B by
      have : ‖b e‖ = 2 * ‖a e‖ := by simp [b,← two_mul,phase_unit _ hw]
      rw [this] at hb
      linarith
    refine ih (s.erase d) (Finset.erase_ssubset hd) (Finset.mem_erase.mpr ⟨ne.symm,he⟩) b ?_
    intro z hz
    have L : (∑ i ∈ s.erase d, b i * phase i z) =
        phase e w * (∑ i ∈ s, a i * phase i z) + ∑ i ∈ s, a i * phase i (w*z) := by
      calc
        _ = ∑ i ∈ s, b i * phase i z := by rw [← s.add_sum_erase _ hd,zero,zero_mul,zero_add]
        _ = _ := by
          rw [Finset.mul_sum,← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [phase_mul]; dsimp [b]; ring
    rw [L]
    refine (norm_add_le ..).trans (add_le_add ?_ (h (w*z) ?_))
    · rw [norm_mul,phase_unit _ hw,one_mul]; exact h z hz
    · rw [pi_norm_le_iff_of_nonneg hR]
      intro i; rw [Pi.mul_apply,norm_mul,hw,one_mul]
      exact (norm_le_pi_norm z i).trans hz

lemma roam_coeff {R : ℝ} (hR : 0 ≤ R)
    {σ : Emb} {f : Poly μ} {B : ℝ}
    (h : ∀ z : μ → ℂ, ‖z‖ ≤ R → ‖roam σ z f‖ ≤ B)
    {e : μ →₀ ℕ} (he : e ∈ f.support) :
    ‖σ (f.coeff e)‖ * R ^ len e ≤ B :=
  phase_bound hR he (fun i => σ (f.coeff i)) (fun z hz => by
    rw [← roam_sum]; exact h z hz)

lemma roam_coeff_exp {r : ℝ} (hr : 0 ≤ r)
    {σ : Emb} {f : Poly μ} {b d : ℝ}
    (h : ∀ z : μ → ℂ, ‖z‖ ≤ Real.exp (-r) → ‖roam σ z f‖ ≤ Real.exp b)
    (e : μ →₀ ℕ) (hd : e ∈ f.support → (len e : ℝ) ≤ d) :
    ‖σ (f.coeff e)‖ ≤ Real.exp (b + d*r) := by
  by_cases he : f.coeff e = 0
  · rw [he,map_zero,norm_zero]; exact (Real.exp_pos _).le
  have mem := mem_support_iff.mpr he
  have u := roam_coeff (Real.exp_pos _).le h mem
  rw [← Real.exp_nat_mul] at u
  apply le_of_mul_le_mul_right _ (Real.exp_pos ((len e:ℝ)*-r))
  refine u.trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right (hd mem) hr])

lemma tendsto_roam {ι : Type*} {U : Filter ι} {σ : ι → Emb} {τ : Emb}
    (hσ : ∀ a, ∀ᶠ i in U, σ i a = τ a) {z : ι → μ → ℂ} {p : μ → ℂ}
    (hz : Tendsto z U (𝓝 p)) (f : Poly μ) :
    Tendsto (fun i => roam (σ i) (z i) f) U (𝓝 (roam τ p f)) := by
  apply ((roam_cont τ f).continuousAt.tendsto.comp hz).congr'
  filter_upwards [eventually_all.mpr (fun e : f.support => hσ (f.coeff e))] with i hi
  change roam τ _ _ = _
  rw [roam_sum,roam_sum]
  exact Finset.sum_congr rfl (fun e he => by
    rw [show σ i (f.coeff e) = _ from hi ⟨e,he⟩])

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
