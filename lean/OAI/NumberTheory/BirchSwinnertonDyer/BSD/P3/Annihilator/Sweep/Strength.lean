module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator.Signal.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Spine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Allowance


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator.Sweep

open P1 P2 P4 Stars Recovery Filter Real Set
open scoped NNReal Topology

def amp (L u : ℝ) : ℝ≥0 := ⟨exp (2*L-u/2), (exp_pos _).le⟩

lemma coe_amp (L u : ℝ) : (amp L u : ℝ) = exp (2*L-u/2) := rfl

def move (L u : ℝ) (p : Seam) : Seam :=
  (amp L u : ℝ) • p.right ⟨u,1⟩

def send (L u : ℝ) (w : Window) : Window :=
  amp L u • w.shift u

lemma send_apply (L u : ℝ) (w : Window) (t : ℝ) :
    send L u w t = exp (2*L-u/2) * w (t-u) := rfl

variable {F : Level}

lemma move_ink (γ : F.G) (L u : ℝ) (w v : Window) :
    ink γ (send L u w) - ink γ (send L u v) =
      move L u (ink γ w - ink γ v) := by
  simp_rw [send, ink_smul, ink_shift, move]
  ext
  simp [mul_sub]

private lemma error {p : Seam} (hp : ∀ a, p.HasDecay a)
    {M : ℝ} (hM : 1 ≤ M) {u L : ℝ} (hu : |u| ≤ 2*L) (k : ℕ) :
    (move L u (p-p.cut L)).decayNorm 1 k ≤
      exp ((5-M)*L) * (cutCost k * p.decayNorm M k) := by
  have h := (hp 1).sub (p.cut_decay L 1)
  refine le_trans ((h.right _).norm_smul ..) ?_
  rw [abs_of_nonneg (amp L u).coe_nonneg]
  refine (mul_le_mul_of_nonneg_left (h.norm_right ⟨u,1⟩ k) (amp L u).coe_nonneg).trans ?_
  have hn : 0 ≤ cutCost k * p.decayNorm M k :=
    mul_nonneg (cutCost_pos k).le (p.decayNorm_nonneg ..)
  conv_lhs => simp only [coe_amp, abs_one, one_mul, ← mul_assoc, ← exp_add]
  refine (mul_le_mul_of_nonneg_left (Seam.cut_tail_norm (hp M) hM L k) (exp_pos _).le).trans ?_
  rw [← mul_assoc, ← exp_add]
  gcongr
  linarith

open Signal

private lemma allowance (γ : F.G) :
    ∀ᶠ L in atTop, ∀ u, |u| ≤ 2*L →
      ∃ x y, Allowance (move L u ((seam γ).cut L)) x y ∧ x ≤ 1 ∧ y ≤ 1 := by
  obtain ⟨k,C,hC,h⟩ := Seam.exists_allowance_le F
  have ht := ((tendsto_exp_neg_atTop_nhds_zero.mul_const
    (cutCost k * (seam γ).decayNorm 6 k)).const_mul C)
  rw [zero_mul, mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with L e u hu
  let s := move L u (seam γ - (seam γ).cut L)
  obtain ⟨x,y,ha,hx,hy⟩ := h s
    ((((atLevel γ).sub (Seam.cut_atLevel (atLevel γ) L)).right _).smul _)
  have hd : s.HasDecay 1 :=
    ((((seam_decay γ 1).sub ((seam γ).cut_decay L 1)).right _).smul _)
  have hs : C * s.decayNorm (1/4) k ≤ 1 := by
    have h' := error (seam_decay γ) (M := 6) (by norm_num) hu k
    rw [show (5:ℝ)-6 = -1 by norm_num, neg_one_mul] at h'
    exact (mul_le_mul_of_nonneg_left ((hd.norm_mono (by norm_num) k).trans h') hC.le).trans e
  refine ⟨x,y,ha.neg.congr ?_,hx.trans hs,hy.trans hs⟩
  rw [show move L u ((seam γ).cut L) - -s = move L u (seam γ) by
    ext; simp [s, move, mul_sub]]
  exact Seam.mem_nulls.mpr (((Seam.mem_nulls.mp (null γ)).right _).smul _)

lemma strength (γ : F.G) (b : ℝ) :
    ∀ᶠ L in atTop, ∀ u : ℝ, |u| ≤ 2*L →
      Powerful b (move L u ((seam γ).cut L)) ∧ b < (move L u ((seam γ).cut L)).mu := by
  have ha := (seam γ).tendsto_mu_cut
  have hb := (seam γ).tendsto_nu_cut
  have pa := tendsto_exp_atTop.atTop_mul_pos (mu_pos γ) ha
  have pb := tendsto_exp_atTop.atTop_mul_pos (nu_pos γ) hb
  filter_upwards [allowance γ,
    ha.eventually (le_mem_nhds (mu_pos γ)), hb.eventually (le_mem_nhds (nu_pos γ)),
    pa.eventually (eventually_ge_atTop (b+1)), pb.eventually (eventually_ge_atTop (b+1))]
      with L h na nb a c u hu
  obtain ⟨x,y,hxy,hx,hy⟩ := h u hu
  rw [abs_le] at hu
  have ml : b + 1 ≤ (move L u ((seam γ).cut L)).mu := by
    simp [move, coe_amp]
    exact a.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) na)
  have mr : b + 1 ≤ (move L u ((seam γ).cut L)).nu := by
    simp [move, coe_amp, TimeType.R, ← mul_assoc, ← exp_add]
    exact c.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) nb)
  exact ⟨⟨x,y,hxy,(add_le_add_right hx b).trans ml,(add_le_add_right hy b).trans mr⟩,
    (lt_add_one b).trans_le ml⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator.Sweep
