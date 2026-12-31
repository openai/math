module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Trial
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Scalar

/-!
# Simultaneous row samples
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Scale Filter


namespace Trial

variable (J : Type) [Fintype J]

def count (n : ℕ) : ℤ := (q n : ℤ) ^ digits J
def baton : HZ := uf.cls (count J)

lemma count_eq (n) : (count J n : ℝ) = (q n : ℝ) ^ digits J := by simp [count]

lemma q_le_count (n) : (q n : ℝ) ≤ count J n := by
  rw [count_eq]
  exact le_self_pow₀ (by exact_mod_cast (q_gt_one n).le) (by unfold digits; omega)

lemma den_baton : Den (baton J) := by
  have : baton J = Q ^ digits J := by unfold baton Q; ultra with n; rfl
  rw [this]
  induction digits J with
  | zero => simpa only [pow_zero] using Den.one
  | succ n ih => rw [pow_succ]; exact ih.mul den_Q

lemma Q_le_baton : Q.intReal ≤ (baton J).intReal := by
  unfold baton Q; ultra with n; rw [Int.cast_natCast]; exact q_le_count _ _

variable {I : ℕ → Type}

lemma round {z : Zrows I} {x : Aqp I}
    (fee : ∀ᶠ n in uf.f, ∀ i, |(z n i : ℝ) - count J n * x.val n i| ≤ (count J n : ℝ) / q n) :
    Round (baton J) z x := by
  refine ⟨den_baton J,fun a => qp_one.of_abs_le ?_⟩
  unfold Q baton
  ultra [a.large,a.eval_eq z,a.eval_eq x.val,fee] with n hn hz hx hf
  have hq : (0:ℝ) < q n := by exact_mod_cast Nat.zero_lt_of_lt (q_gt_one n)
  rw [hz hn,hx hn,Int.cast_natCast,div_sub' (hq.trans_le (q_le_count J n)).ne', abs_mul, abs_div]
  growth [hf (a.pick n hn),hq,q_le_count J n]

variable {J} (X : J → Aqp I)

def samples (n : ℕ) (i : I n) : Trial J :=
  atTag (q n) (count J n) (fun j => (X j).val n i)

lemma good :
    ∀ᶠ n in uf.f, ∀ i, (samples X n i).Good (q n) (count J n) (fun j => (X j).val n i) := by
  have hs : ∀ᶠ n in uf.f, ∀ j i, |(X j).val n i| ≤ (q n : ℝ) / 2 := by
    rw [eventually_all]
    intro j
    obtain ⟨c,hc,e⟩ := (Selector.test_qp _).mp (X j).property
    have t : c ≤ Q.intReal / 2 := by growth [Q_space hc,hc,huge_N,topCut_ge]
    unfold Q at t
    have : c ≤ uf.cls (fun n => (q n : ℝ) / 2) := t.trans (by ultra with n; simp)
    ultra at this
    filter_upwards [this,e] with n k e i using (e i).trans k
  filter_upwards [hs] with n g i
  apply atTag_good
  · exact_mod_cast q_gt_one n
  · rw [count_eq]
  · exact fun j => g j i

lemma round_root : Round (baton J) (fun n i => (samples X n i).root) 1 := by
  apply round
  filter_upwards [good X] with n g i
  have hq : (2:ℝ) ≤ q n := by exact_mod_cast q_gt_one n
  simpa using (g i).root_err hq (by linarith [q_le_count J n])

lemma round_leaf (j) : Round (baton J) (fun n i => (samples X n i).leaf j) (X j) := by
  apply round
  filter_upwards [good X] with n g i
  have hq : (2:ℝ) ≤ q n := by exact_mod_cast q_gt_one n
  exact (g i).leaf_err hq (by linarith [q_le_count J n]) j

end Trial

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
