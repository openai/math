module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Wave

/-!
# Compact exhaustion of packet profiles, staying within packets

We imposed *strict* length > 1 to allow trimming intervals.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Quaternion Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09

namespace Wave

/-- Density scaling factor, increasing to one. -/
def trimFactor (n : ℕ) : ℝ := 1 - 1 / ((n:ℝ) + 2)

lemma trimFactor_pos (n : ℕ) : 0 < trimFactor n := by
  rw [trimFactor, sub_pos, div_lt_one (by positivity)]
  linarith [(Nat.cast_nonneg (α := ℝ) n)]

lemma trimFactor_lt_one (n : ℕ) : trimFactor n < 1 :=
  sub_lt_self _ (by positivity)

lemma strictMono_trimFactor : StrictMono trimFactor := by
  intro n m h
  unfold trimFactor
  gcongr

lemma tendsto_trimFactor : Tendsto trimFactor atTop (𝓝 1) := by
  have : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa only [sub_zero] using! (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_const_nhds.div_atTop this (a := (1:ℝ)))

variable (w : Wave)

def margin (n : ℕ) : ℝ := (1 - trimFactor n) * (w.L - 1) / 2


lemma margin_pos (n : ℕ) : 0 < w.margin n :=
  div_pos (mul_pos (sub_pos.mpr (trimFactor_lt_one n))
    (sub_pos.mpr w.one_lt_L)) (by norm_num)

lemma margin_lt (n : ℕ) : 1 + 2 * w.margin n < w.L := by
  have := mul_pos (trimFactor_pos n) (sub_pos.mpr w.one_lt_L)
  unfold margin
  linarith

lemma strictAnti_margin : StrictAnti w.margin := by
  intro n m h
  have := sub_pos.mpr w.one_lt_L
  unfold margin
  gcongr
  exact strictMono_trimFactor h

lemma tendsto_margin : Tendsto w.margin atTop (𝓝 0) := by
  simpa using! (((tendsto_trimFactor.const_sub 1).mul_const (w.L-1)).div_const 2)

/-- Scaling of moments. -/
def gain (n : ℕ) : ℝ := trimFactor n * (w.L - 2 * w.margin n) / w.L

lemma gain_pos (n : ℕ) : 0 < w.gain n :=
  div_pos (mul_pos (trimFactor_pos n) (by linarith [w.margin_lt n])) w.L_pos

lemma gain_lt_one (n : ℕ) : w.gain n < 1 := by
  rw [gain, div_lt_one w.L_pos]
  exact lt_trans (mul_lt_of_lt_one_left (by linarith [w.margin_lt n])
    (trimFactor_lt_one n)) (by linarith [w.margin_pos n])

lemma tendsto_gain : Tendsto w.gain atTop (𝓝 1) := by
  simpa [w.L_pos.ne'] using!
    (tendsto_trimFactor.mul ((w.tendsto_margin.const_mul 2).const_sub w.L)).div_const w.L

/-- Trim the interval and decrease density. -/
def shrink (n : ℕ) : Wave where
  q := w.gain n • w.q
  b := w.gain n * w.b
  left := w.left + w.margin n
  right := w.right - w.margin n
  amp := by
    rw [norm_smul, Real.norm_of_nonneg (w.gain_pos n).le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left w.amp (w.gain_pos n).le
  len := by
    have := w.margin_lt n
    unfold L at this
    linarith

section
variable (n : ℕ)

lemma q_shrink : (w.shrink n).q = w.gain n • w.q := rfl
lemma b_shrink : (w.shrink n).b = w.gain n * w.b := rfl
lemma left_shrink : (w.shrink n).left = w.left + w.margin n := rfl
lemma right_shrink : (w.shrink n).right = w.right - w.margin n := rfl

lemma L_shrink : (w.shrink n).L = w.L - 2 * w.margin n := by
  rw [L, left_shrink, right_shrink, L]
  ring

lemma star_shrink : star (w.shrink n) = (star w).shrink n := by
  apply Wave.ext <;> simp [q_shrink, b_shrink, left_shrink, right_shrink,
    gain, margin] <;> ring

lemma b_shrink_le : (w.shrink n).b ≤ w.b :=
  mul_le_of_le_one_left w.b_nonneg (w.gain_lt_one n).le

lemma gain_div : w.gain n / (w.shrink n).L = trimFactor n / w.L := by
  rw [gain, ← L_shrink]
  have := (w.shrink n).L_pos.ne'
  field_simp

lemma b_div_shrink_le : (w.shrink n).b / (w.shrink n).L ≤ w.b / w.L := by
  rw [b_shrink, mul_comm, mul_div_assoc, gain_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right w.b_nonneg (trimFactor_lt_one n).le) w.L_pos.le

lemma δ_shrink_le : (w.shrink n).δ ≤ w.δ := by
  have h (v : Wave) : v.δ = (v.b / v.L) * Real.sqrt v.L := by
    rw [δ, div_mul_eq_mul_div, div_eq_div_iff (Real.sqrt_pos.mpr v.L_pos).ne'
      v.L_pos.ne', mul_assoc, Real.mul_self_sqrt v.L_pos.le]
  rw [h, h]
  exact mul_le_mul (w.b_div_shrink_le n)
    (Real.sqrt_le_sqrt (by rw [L_shrink]; linarith [w.margin_pos n]))
    (Real.sqrt_nonneg _) (div_nonneg w.b_nonneg w.L_pos.le)

lemma mass_shrink_le : (w.shrink n).mass ≤ w.mass := by
  simp only [mass, mul_div_assoc]
  refine mul_le_mul ?_ (w.b_div_shrink_le n)
    (div_nonneg (b_nonneg _) (L_pos _).le) ?_
  · rw [left_shrink, right_shrink]
    gcongr <;> linarith [w.margin_pos n]
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (by linarith [w.left_lt_right])))

lemma comass_shrink_le : (w.shrink n).comass ≤ w.comass := by
  rw [comass, star_shrink]
  exact mass_shrink_le _ _

end

lemma tendsto_q_shrink :
    Tendsto (fun n => (w.shrink n).q) atTop (𝓝 w.q) := by
  simpa [q_shrink] using w.tendsto_gain.smul (tendsto_const_nhds (x := w.q))

lemma tendsto_b_shrink :
    Tendsto (fun n => (w.shrink n).b) atTop (𝓝 w.b) := by
  simpa [b_shrink] using w.tendsto_gain.mul_const w.b

lemma tendsto_left_shrink :
    Tendsto (fun n => (w.shrink n).left) atTop (𝓝 w.left) := by
  simpa [left_shrink] using w.tendsto_margin.const_add w.left

lemma tendsto_right_shrink :
    Tendsto (fun n => (w.shrink n).right) atTop (𝓝 w.right) := by
  simpa [right_shrink] using w.tendsto_margin.const_sub w.right

lemma tendsto_L_shrink :
    Tendsto (fun n => (w.shrink n).L) atTop (𝓝 w.L) :=
  w.tendsto_right_shrink.sub w.tendsto_left_shrink

lemma tendsto_δ_shrink :
    Tendsto (fun n => (w.shrink n).δ) atTop (𝓝 w.δ) :=
  w.tendsto_b_shrink.div w.tendsto_L_shrink.sqrt (Real.sqrt_pos.mpr w.L_pos).ne'

lemma tendsto_mass_shrink :
    Tendsto (fun n => (w.shrink n).mass) atTop (𝓝 w.mass) :=
  ((((w.tendsto_left_shrink.neg.div_const 2).rexp.sub
    (w.tendsto_right_shrink.neg.div_const 2).rexp).const_mul 2).mul
      w.tendsto_b_shrink).div w.tendsto_L_shrink w.L_pos.ne'

lemma tendsto_comass_shrink :
    Tendsto (fun n => (w.shrink n).comass) atTop (𝓝 w.comass) := by
  simp only [comass, star_shrink]
  exact tendsto_mass_shrink _

variable {G : QGroup}

lemma harmonic_shrink (n : ℕ) (x : G) :
    (w.shrink n).harmonic x = w.gain n * w.harmonic x := by
  rw [harmonic, harmonic, q_shrink, b_shrink, real_inner_smul_right]
  ring

lemma density_shrink (n : ℕ) (z : Z G) :
    (w.shrink n).density z = trimFactor n * w.density z := by
  rw [density, density, harmonic_shrink, mul_comm (w.gain n), ← mul_assoc,
    mul_div_assoc, gain_div]
  ring

lemma I_shrink_subset (n : ℕ) : (w.shrink n).I ⊆ w.I := by
  rw [I, left_shrink, right_shrink]
  exact Ioo_subset_Ioo (by linarith [w.margin_pos n]) (by linarith [w.margin_pos n])

lemma tendsto_profile_shrink (z : Z G) :
    Tendsto (fun n => (w.shrink n).profile G z) atTop (𝓝 (w.profile G z)) := by
  by_cases hz : z.t ∈ w.I
  · rw [profile_of_mem w hz, ← one_mul (w.density z)]
    refine (tendsto_trimFactor.mul_const _).congr' ?_
    filter_upwards [w.tendsto_left_shrink.eventually (gt_mem_nhds hz.1),
      w.tendsto_right_shrink.eventually (lt_mem_nhds hz.2)] with n hn hn'
    rw [profile_of_mem _ (show z.t ∈ (w.shrink n).I from ⟨hn,hn'⟩),
      density_shrink]
  · rw [profile_of_notMem w hz]
    refine tendsto_const_nhds.congr fun n => ?_
    exact (profile_of_notMem _ (fun h => hz (w.I_shrink_subset n h))).symm

private lemma density_pos_iff (z : Z G) : 0 < w.density z ↔ 0 < w.b := by
  rw [density, div_pos_iff_of_pos_right w.L_pos,
    mul_pos_iff_of_pos_left (Real.exp_pos _)]
  constructor <;> intro h <;> linarith [w.harmonic_bounds z.g]

private lemma closure_hypo {y : Z G × ℝ} (hy : y ∈ closure (w.profile G).hypo) :
    y.1.t ∈ Icc w.left w.right ∧ 0 ≤ y.2 ∧ y.2 ≤ w.density y.1 ∧ 0 < w.b := by
  have hclosed : IsClosed {y : Z G × ℝ | y.1.t ∈ Icc w.left w.right ∧
      0 ≤ y.2 ∧ y.2 ≤ w.density y.1 ∧ 0 < w.b} :=
    (isClosed_Icc.preimage (Z.continuous_t.comp continuous_fst)).inter
      ((isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le continuous_snd (w.continuous_density.comp continuous_fst)).inter
          (show IsClosed { _y : Z G × ℝ | 0 < w.b } by by_cases h : 0 < w.b <;> simp [h])))
  refine closure_minimal ?_ hclosed hy
  rintro y ⟨h0,h⟩
  have hm : y.1.t ∈ w.I := by
    by_contra hn
    rw [w.profile_of_notMem hn] at h
    exact h.not_ge h0
  rw [w.profile_of_mem hm] at h
  exact ⟨Ioo_subset_Icc_self hm,h0,h.le,(w.density_pos_iff _).mp (h0.trans_lt h)⟩

open scoped OAI.NumberTheory.BSD.RADCOM.Profile in
lemma compactlyBelow_shrink_shrink (G : QGroup) {m n : ℕ} (hmn : m < n) :
    (w.shrink m).profile G ≪ₚ (w.shrink n).profile G := by
  intro y hy
  obtain ⟨ht,h0,h,hb⟩ := closure_hypo _ hy
  refine ⟨h0, h.trans_lt ?_⟩
  have ht' : y.1.t ∈ (w.shrink n).I := by
    rw [left_shrink, right_shrink] at ht
    rw [I, left_shrink, right_shrink]
    constructor <;> linarith [ht.1, ht.2, w.strictAnti_margin hmn]
  rw [profile_of_mem _ ht', density_shrink, density_shrink]
  exact mul_lt_mul_of_pos_right (strictMono_trimFactor hmn)
    ((w.density_pos_iff _).mpr (hb.trans_le (w.b_shrink_le m)))

end Wave

namespace Packet

/-- Exhaustion by smaller packets. -/
def shrink (p : Packet) (n : ℕ) : Packet :=
  fold (fun w => (w.shrink n).packet) p

@[simp] lemma shrink_zero (n : ℕ) : (0 : Packet).shrink n = 0 := fold_zero _

@[simp] lemma shrink_packet (w : Wave) (n : ℕ) :
    w.packet.shrink n = (w.shrink n).packet := fold_packet _ _

@[simp] lemma shrink_add (p t : Packet) (n : ℕ) :
    (p + t).shrink n = p.shrink n + t.shrink n := fold_add _ _ _

variable (p : Packet)

lemma star_shrink (n : ℕ) : star (p.shrink n) = (star p).shrink n := by
  induction p <;> simp [Wave.star_shrink, *]

lemma b_shrink_le (n : ℕ) : (p.shrink n).b ≤ p.b := by
  induction p with
  | zero => simp
  | wave w => simp [w.b_shrink_le]
  | add _ _ ih jh =>
    rw [shrink_add, b_add, b_add]
    exact add_le_add ih jh

lemma δ_shrink_le (n : ℕ) : (p.shrink n).δ ≤ p.δ := by
  induction p with
  | zero => simp
  | wave w => simp [w.δ_shrink_le]
  | add _ _ ih jh =>
    rw [shrink_add, δ_add, δ_add]
    exact add_le_add ih jh

lemma mass_shrink_le (n : ℕ) : (p.shrink n).mass ≤ p.mass := by
  induction p with
  | zero => simp
  | wave w => simp [w.mass_shrink_le]
  | add _ _ ih jh =>
    rw [shrink_add, mass_add, mass_add]
    exact add_le_add ih jh

lemma comass_shrink_le (n : ℕ) : (p.shrink n).comass ≤ p.comass := by
  induction p with
  | zero => simp
  | wave w => simp [w.comass_shrink_le]
  | add _ _ ih jh =>
    rw [shrink_add, comass_add, comass_add]
    exact add_le_add ih jh

lemma tendsto_q_shrink :
    Tendsto (fun n => (p.shrink n).q) atTop (𝓝 p.q) := by
  induction p with
  | zero => simp
  | wave w => simp [w.tendsto_q_shrink]
  | add _ _ ih jh => simpa using ih.add jh

lemma tendsto_b_shrink :
    Tendsto (fun n => (p.shrink n).b) atTop (𝓝 p.b) := by
  induction p with
  | zero => simp
  | wave w => simp [w.tendsto_b_shrink]
  | add _ _ ih jh => simpa using ih.add jh

lemma tendsto_δ_shrink :
    Tendsto (fun n => (p.shrink n).δ) atTop (𝓝 p.δ) := by
  induction p with
  | zero => simp
  | wave w => simp [w.tendsto_δ_shrink]
  | add _ _ ih jh => simpa using ih.add jh

lemma tendsto_mass_shrink :
    Tendsto (fun n => (p.shrink n).mass) atTop (𝓝 p.mass) := by
  induction p with
  | zero => simp
  | wave w => simp [w.tendsto_mass_shrink]
  | add _ _ ih jh => simpa using ih.add jh

lemma tendsto_comass_shrink :
    Tendsto (fun n => (p.shrink n).comass) atTop (𝓝 p.comass) := by
  induction p with
  | zero => simp
  | wave w => simp [w.tendsto_comass_shrink]
  | add _ _ ih jh => simpa using ih.add jh

lemma tendsto_profile_shrink {G : QGroup} (z : Z G) :
    Tendsto (fun n => (p.shrink n).profile G z) atTop (𝓝 (p.profile G z)) := by
  induction p with
  | zero => simp
  | wave w => simp [w.tendsto_profile_shrink]
  | add _ _ ih jh => simpa using ih.add jh

end Packet
end OAI.NumberTheory.BSD.RADCOM.C09
