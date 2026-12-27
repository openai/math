module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open Filter Real Set

structure Bend where
  a : ℚ
  b : ℚ
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  small : a + b < 1

def ClosedCover {m} (S : Fin m → Bend) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∃ j, (S j).a ≤ t ∧ (S j).b ≤ 1 - t

def Interiors {m} (S : Fin m → Bend) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∃ j, ((S j).a = 0 ∨ (S j).a < t) ∧
    ((S j).b = 0 ∨ (S j).b < 1 - t)

/-- Left endpoint `j/m` of a splitting interval.
The complementary endpoint weight is `share j.rev`. -/
def share {m} (j : Fin m) : ℚ := j.val / (m : ℚ)

lemma share_nonneg {m} (j : Fin m) : 0 ≤ share j := by unfold share; positivity

lemma share_lt {m} (j : Fin m) : share j < 1 :=
  (div_lt_one (by exact_mod_cast j.pos)).mpr (by exact_mod_cast j.isLt)

lemma share_add {m} (j : Fin m) : share j + share j.rev = 1 - 1 / (m : ℚ) := by
  have hp : 0 < (m : ℚ) := by exact_mod_cast j.pos
  rw [share, share, ← add_div, one_sub_div hp.ne']
  congr 1
  rw [eq_sub_iff_add_eq]
  exact_mod_cast show j.val + j.rev.val + 1 = m by simp [Fin.rev]; omega

namespace Bend

variable {m : ℕ} (J : Bend)

def gap := 1 - J.a - J.b
lemma gap_pos : 0 < J.gap := by unfold gap; linarith [J.small]
lemma gap_le_one : J.gap ≤ 1 := by unfold gap; linarith [J.a_nonneg,J.b_nonneg]

def uniform (j : Fin m) : Bend :=
  ⟨share j, share j.rev, share_nonneg _, share_nonneg _, by
    rw [share_add, sub_lt_self_iff]
    have := j.pos; positivity⟩

lemma uniform_gap (j : Fin m) : (uniform j).gap = 1 / m := by
  unfold gap uniform; linarith [share_add j]

lemma uniform_cover (hm : 0 < m) : ClosedCover (m:=m) uniform := by
  have hm' : 0 < (m : ℝ) := by positivity
  rintro t ⟨h0,h1⟩
  obtain ⟨j,hj,hj'⟩ : ∃ j : Fin m, j.val ≤ t*m ∧ t*m ≤ j.val + 1 := by
    rcases h1.eq_or_lt with rfl|h
    · use ⟨m-1, by omega⟩
      simp [Nat.cast_sub (show 1 ≤ m by omega)]
    · have ht : t*m < m := by nlinarith
      exact ⟨⟨_, (Nat.floor_lt' hm.ne').mpr ht⟩,
        Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
  refine ⟨j, ?_, ?_⟩
  · simpa [uniform,share] using (div_le_iff₀ hm').mpr hj
  · have e : (j.val:ℝ)+j.rev.val+1 = m := by
      exact_mod_cast show j.val + j.rev.val + 1 = m by simp [Fin.rev]; omega
    simp [uniform,share]
    exact (div_le_iff₀ hm').mpr (by linarith)

end Bend

/-- One overlap per pair of adjacent cells (or just [0,1] for one cell). -/
lemma mesh_interiors (m : ℕ) (hm : 0 < m) :
    ∃ k ≤ m, ∃ S : Fin k → Bend, Interiors S ∧
      ∀ j, ∃ l r : ℕ, l+r ≤ m ∧ m ≤ l+r+2 ∧
        (S j).a * m = l ∧ (S j).b * m = r := by
  obtain _|m := m
  · omega
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · exact ⟨1,le_rfl, fun _ => ⟨0,0,le_rfl,le_rfl,by norm_num⟩,
      fun _ _ => ⟨0,.inl rfl,.inl rfl⟩, fun _ => ⟨0,0,by simp⟩⟩
  let r (j : Fin m) : ℚ := j.val / ((m:ℚ)+1)
  have e (j : Fin m) : r j + r j.rev = 1 - 2 / ((m:ℚ)+1) := by
    have : (j.val:ℚ) + j.rev.val + 1 = m := by
      exact_mod_cast show j.val + j.rev.val + 1 = m by simp [Fin.rev]; omega
    unfold r
    rw [← add_div, one_sub_div (by positivity : (m:ℚ)+1 ≠ 0)]; congr 1; linarith
  let S (j : Fin m) : Bend :=
    ⟨r j, r j.rev, by unfold r; positivity, by unfold r; positivity,
      by rw [e,sub_lt_self_iff]; positivity⟩
  refine ⟨m,m.le_succ,S,fun t ht => ?_,fun j => ?_⟩
  · have relax (j : Fin m) {t : ℝ} (h : (share j:ℝ) ≤ t) : r j = 0 ∨ r j < t := by
      rcases Nat.eq_zero_or_pos j.val with hj|hj
      · exact .inl (by simp [r,hj])
      right; refine lt_of_lt_of_le ?_ h
      simp [share,r]; gcongr; simp
    obtain ⟨j,h₁,h₂⟩ := Bend.uniform_cover hm t ht
    exact ⟨j,relax _ h₁,relax _ h₂⟩
  · have ej : j.val + j.rev.val + 1 = m := by simp [Fin.rev]; omega
    refine ⟨j.val,j.rev.val, by omega, by omega, ?_, ?_⟩ <;>
      exact (Nat.cast_succ m : (m.succ:ℚ) = _).symm ▸ div_mul_cancel₀ _ (by positivity)

lemma Bend.gap_mesh {J : Bend} {m l r : ℕ} (hle : m ≤ l+r+2)
    (ha : J.a * m = l) (hb : J.b * m = r) : (J.gap : ℝ) * m ≤ 2 := by
  have : J.gap * m ≤ 2 := by
    rw [Bend.gap, sub_mul, sub_mul, one_mul, ha, hb]
    linarith [show (m:ℚ) ≤ l+r+2 by exact_mod_cast hle]
  exact_mod_cast this

lemma tiny_interiors {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (S : Fin m → Bend), Interiors S ∧ ∀ j, ((S j).gap : ℝ) ≤ ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2 / ε)
  have hm0 : 0 < (m : ℝ) := (by positivity : 0 < 2/ε).trans hm
  obtain ⟨k,_,S,hi,h⟩ := mesh_interiors m (Nat.cast_pos.mp hm0)
  refine ⟨k,S,hi,fun j => ?_⟩
  obtain ⟨_,_,_,hle,ha,hb⟩ := h j
  apply le_of_mul_le_mul_right _ hm0
  exact (Bend.gap_mesh hle ha hb).trans (by linarith [(div_lt_iff₀ hε).mp hm])

variable {m : ℕ} {S : Fin m → Bend}

lemma Interiors.capture (h : Interiors S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {l r : ℝ}, 0 ≤ l → 0 ≤ r → l+r ≤ 1 → 1-ε ≤ l+r →
      ∃ j, (S j).a ≤ l ∧ (S j).b ≤ r := by
  let U (q : ℚ) := {t : ℝ | q = 0 ∨ q < t}
  have ho (q) : IsOpen (U q) := by
    by_cases e : q = 0
    · simp [U,e]
    · simpa [U,e,Ioi] using (isOpen_Ioi (a:=(q:ℝ)))
  let V j := U (S j).a ∩ (fun t => 1-t) ⁻¹' U (S j).b
  have hc : Icc (0:ℝ) 1 ⊆ ⋃ j, V j := fun t ht => mem_iUnion.mpr (h t ht)
  obtain ⟨ε,hε,hit⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun j => (ho _).inter ((ho _).preimage (continuous_const.sub continuous_id'))) hc
  refine ⟨ε/2, by positivity, ?_⟩
  intro l r hl hr hle hge
  obtain ⟨j,hj⟩ := hit l ⟨hl,by linarith⟩
  have clip {t : ℝ} {q} (ht : 0 ≤ t) (h : t ∈ U q) : (q:ℝ) ≤ t :=
    h.elim (fun e => by simpa [e]) le_of_lt
  refine ⟨j, clip hl (hj (Metric.mem_ball_self hε)).1, clip hr ?_⟩
  have hit' : 1-r ∈ Metric.ball l ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith
  simpa using (show 1-(1-r) ∈ U _ from (hj hit').2)

private lemma discrete {q : ℚ} : ∀ᶠ n : ℕ in atTop, ∀ j : Fin n.factorial,
    q ≤ share j + (1/2) / (n.factorial:ℚ) → q ≤ share j := by
  filter_upwards [eventually_ge_atTop q.den] with n hn j hj
  obtain ⟨d,hd⟩ := Nat.dvd_factorial q.den_pos hn
  have hf : 0 < (n.factorial:ℚ) := by positivity
  rw [share, ← add_div, le_div_iff₀ hf] at hj
  rw [share, le_div_iff₀ hf]
  have e : q * n.factorial = ((q.num * d : ℤ) : ℚ) := by
    rw [hd, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]; simp
  rw [e] at hj ⊢
  have h : q.num * d < (j.val : ℤ)+1 := by
    exact_mod_cast lt_of_le_of_lt hj (show _ < (j.val:ℚ)+1 by linarith)
  exact_mod_cast Int.le_of_lt_add_one h

lemma ClosedCover.refinement (h : ClosedCover S) :
    ∀ᶠ n : ℕ in atTop, ∀ j : Fin n.factorial, ∃ k,
      (S k).a ≤ share j ∧ (S k).b ≤ share j.rev := by
  filter_upwards [eventually_all.mpr fun k => discrete (q:=(S k).a),
    eventually_all.mpr fun k => discrete (q:=(S k).b)] with n ha hb j
  let half := (1/2) / (n.factorial:ℚ)
  let t := share j + half
  have h₁ : 0 ≤ t := add_nonneg (share_nonneg _) (by unfold half; positivity)
  have e : share j.rev + half = 1 - t := by
    have : half + half = 1 / (n.factorial:ℚ) := by unfold half; ring
    unfold t; linarith [share_add j]
  have h₂ : t ≤ 1 := sub_nonneg.mp (e ▸ add_nonneg (share_nonneg _) (by unfold half; positivity))
  obtain ⟨k,ha',hb'⟩ := h t ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  exact ⟨k, ha k j (by exact_mod_cast ha'), hb k j.rev (e.symm ▸ by exact_mod_cast hb')⟩

/-! ### Log-sum-exp -/

def lse (a b : ℝ) := log (exp a + exp b)
lemma exp_lse (a b : ℝ) : exp (lse a b) = exp a + exp b :=
  exp_log (by positivity)

lemma left_le_lse (a b) : a ≤ lse a b := by
  rw [← exp_le_exp, exp_lse]; exact le_add_of_nonneg_right (exp_nonneg _)

lemma lse_mono {a b c d} (ha : a ≤ c) (hb : b ≤ d) : lse a b ≤ lse c d := by
  rw [← exp_le_exp, exp_lse, exp_lse]; gcongr

lemma lse_translate (a b c) : lse (a+c) (b+c) = lse a b + c := by
  apply exp_injective
  rw [exp_lse, exp_add, exp_add, exp_add, exp_lse, add_mul]

lemma lse_self (a) : lse a a = a + log 2 := by
  apply exp_injective
  rw [exp_lse, exp_add, exp_log (by norm_num : (0:ℝ)<2), mul_two]

lemma lse_le (a b) : lse a b ≤ max a b + log 2 :=
  lse_self _ ▸ lse_mono (le_max_left ..) (le_max_right ..)

lemma log_two_small : log 2 < 1 := by
  rw [log_lt_iff_lt_exp (by norm_num : (0:ℝ)<2)]
  simpa only [one_add_one_eq_two] using Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)

/-! ### Interval cost -/

namespace Bend

variable (J : Bend)

def h₂ := sSup (binEntropy '' Icc J.a (1 - J.b))

private lemma ends : (J.a:ℝ) < 1 - J.b := by
  rw [lt_sub_iff_add_lt]
  exact_mod_cast J.small

lemma entropy_le {z} (hz : z ∈ Icc (J.a:ℝ) (1 - J.b)) :
    binEntropy z ≤ J.h₂ :=
  le_csSup ⟨log 2, by rintro _ ⟨_,_,rfl⟩; exact binEntropy_le_log_two⟩
    (mem_image_of_mem _ hz)

lemma h₂_le : J.h₂ ≤ log 2 := by
  refine csSup_le ((nonempty_Icc.mpr J.ends.le).image _) ?_
  rintro _ ⟨_,_,rfl⟩; exact binEntropy_le_log_two

lemma h₂_nonneg : 0 ≤ J.h₂ := by
  apply le_trans _ (J.entropy_le ⟨le_rfl,J.ends.le⟩)
  exact binEntropy_nonneg (by exact_mod_cast J.a_nonneg)
    (J.ends.le.trans (sub_le_self _ (by exact_mod_cast J.b_nonneg)))

end Bend
/-- A dual certificate; applies also for completed shares averaging to an endpoint. -/
lemma le_entropy {h t : ℝ} (h₀ : 0 ≤ t) (h₁ : 0 ≤ 1 - t)
    (H : ∀ X Y, h + t * X + (1 - t) * Y ≤ lse X Y) :
    h ≤ binEntropy t := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have relax {s : ℝ} (hs : 0 ≤ s) : s * log s ≤ s * log (s+ε/2) := by
    rcases hs.eq_or_lt with rfl|hs
    · simp
    exact mul_le_mul_of_nonneg_left (log_le_log hs (by linarith)) hs.le
  specialize H (log (t+ε/2)) (log (1-t+ε/2))
  rw [lse,exp_log (by positivity),exp_log (by positivity),
    show t+ε/2+(1-t+ε/2) = 1+ε by ring] at H
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  linarith [relax h₀, relax h₁, log_le_sub_one_of_pos (show 0 < 1 + ε by positivity)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
