module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Pacing forecast accuracy

Polynomial rescaling in the budget preserves both adaptive rates.
And in particular, sufficiently large budget b gives accuracy
2⁻ʲ whenever 2ʲ ≤ b.
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
open Filter

variable {T : Target} {D : Disk}

theorem Within.mono {ε ε' : ℝ} {x : Forecast} (h : Within T D ε x) (le : ε ≤ ε') :
    Within T D ε' x where
  rank := h.rank
  volume := h.volume.trans le
  count := h.count
  frame := h.frame
  match_poles := by
    obtain ⟨W,hW,hm⟩ := h.match_poles
    exact ⟨W,hW,fun a => ⟨(hm a).1,(hm a).2.1.trans le,(hm a).2.2.trans le⟩⟩
  remainder := by
    obtain ⟨f,hf,hm⟩ := h.remainder
    exact ⟨f,hf,fun w hw => (hm w hw).trans le⟩

variable {f g : ℕ → Forecast}

theorem Accurate.congr (h : Accurate T D f) (he : f =ᶠ[atTop] g) : Accurate T D g where
  general σ hσ hcnt := by
    obtain ⟨c,hc,hev⟩ := h.general σ hσ hcnt
    refine ⟨c,hc,?_⟩
    filter_upwards [hev,he] with b hb e
    rwa [← e]
  special tight := by
    obtain ⟨δ,hδ,hev⟩ := h.special tight
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hev,he] with b hb e
    rwa [← e]

theorem Accurate.comp (h : Accurate T D f) {B : ℕ → ℕ}
    {d : ℕ} (hd : 0 < d) (le : ∀ᶠ b in atTop, b ≤ B b ^ d) :
    Accurate T D (f ∘ B) := by
  have tend : Tendsto B atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [le,eventually_ge_atTop (k^d)] with b hb hk
    exact le_of_pow_le_pow_left₀ (by positivity) (by positivity) (le_trans hk hb)
  constructor
  · intro σ hσ hcnt
    obtain ⟨c,hc,hev⟩ := h.general σ hσ hcnt
    let t := 1 + 1/(σ-1)
    have ht : 0 < t := by
      have : 0 < σ-1 := by linarith
      unfold t; positivity
    refine ⟨c / d^t, by positivity, ?_⟩
    filter_upwards [le,tend.eventually hev,eventually_ge_atTop 1] with b hb hyes hb₁
    apply hyes.mono
    rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
    change c / d^t * Real.log b ^ t ≤ _
    have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb₁
    have logle : Real.log b / d ≤ Real.log (B b) := by
      rw [div_le_iff₀' (by positivity : (0:ℝ) < d), ← Real.log_pow]
      exact Real.log_le_log (by linarith) (by exact_mod_cast hb)
    rw [div_mul_eq_mul_div, mul_div_assoc,
      ← Real.div_rpow (Real.log_nonneg hb1) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (div_nonneg (Real.log_nonneg hb1) (by positivity)) logle ht.le) hc.le
  · intro tight
    obtain ⟨δ,hδ,hev⟩ := h.special tight
    refine ⟨δ/d, by positivity, ?_⟩
    filter_upwards [le,tend.eventually hev] with b hb hyes
    apply hyes.mono
    rw [Real.exp_le_exp,neg_le_neg_iff]
    calc
      _ ≤ ((B b : ℝ) ^ d) ^ (δ/d) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hb) (by positivity)
      _ = _ := by rw [← Real.rpow_natCast_mul (by positivity),
        mul_div_cancel₀ _ (by positivity)]

theorem Accurate.comp_nthRoot (h : Accurate T D f) {n : ℕ} (hn : 0 < n) :
    Accurate T D (f ∘ Nat.nthRoot n) := by
  apply h.comp (d := 2*n) (by positivity)
  filter_upwards [eventually_ge_atTop (2^n)] with b hb
  have h₂ := (Nat.le_nthRoot_iff hn.ne').mpr hb
  rw [pow_mul]
  exact le_trans (Nat.lt_pow_nthRoot_add_one hn.ne' b).le
    (Nat.pow_le_pow_left (by nlinarith) _)

theorem Accurate.within_ulp (h : Accurate T D f) :
    ∀ᶠ b in atTop, ∀ j : ℕ, 2^j ≤ b → Within T D ((2:ℝ)^j)⁻¹ (f b) := by
  have count : T.count =O[atTop] fun R => R ^ (3 : ℝ) := by
    norm_num
    exact T.spectrum.count
  obtain ⟨c,hc,hev⟩ := h.general 3 (by norm_num) count
  let α : ℝ := 1/(3-1)
  have hb : ∀ᶠ b : ℕ in atTop, 1/c ≤ Real.log b ^ α :=
    ((tendsto_rpow_atTop (by unfold α; norm_num : 0 < α)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop _)
  filter_upwards [hev,hb,eventually_gt_atTop 1] with b hyes hb hb1 j hj
  apply hyes.mono
  calc
    _ ≤ Real.exp (-Real.log b) := by
      rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff]
      have hg := Real.log_pos (by exact_mod_cast hb1 : (1:ℝ) < b)
      rw [Real.rpow_add hg, Real.rpow_one, mul_left_comm]
      exact le_mul_of_one_le_right hg.le ((div_le_iff₀' hc).mp hb)
    _ ≤ _ := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      exact inv_anti₀ (by positivity) (by exact_mod_cast hj)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
