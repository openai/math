module

public import OAI.Combinatorics.Langlands.Crossing.Pack.Layout.Identity

/-!
# Bounds on the constructed plan
-/

noncomputable section
namespace OAI.Combinatorics.Langlands.Crossing.Pack

open Real OPlan Finset

public theorem log_le_one : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

variable (g : Grid)

theorem cases_card : Fintype.card g.Case = 4*(2*g.P+1) := by
  simp only [Grid.Case,Fintype.card_prod,Fintype.card_bool,Grid.Page,Fintype.card_coe,Int.card_Icc]
  omega

theorem token_le : log (Fintype.card g.Token) ≤ 2*g.w := by
  have hp : (0:ℝ) < g.w := by exact_mod_cast g.wp
  rw [g.card_token,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul hp.ne' (by positivity),log_pow]
  linarith [log_le_sub_one_of_pos hp,mul_le_mul_of_nonneg_left log_le_one hp.le]

theorem token_log : 0 ≤ log (Fintype.card g.Token) :=
  log_nonneg (by exact_mod_cast g.token_pos)

theorem slack_pos : 0 < slack g.Token := by
  rw [slack,Fintype.card_prod]
  exact Nat.mul_pos g.token_pos g.token_pos

theorem slack_bound : log (slack g.Token) ≤ 4*g.w := by
  have hp : (Fintype.card g.Token : ℝ) ≠ 0 := by exact_mod_cast g.token_pos.ne'
  rw [slack,Fintype.card_prod,Nat.cast_mul,log_mul hp hp]
  linarith [token_le g]

def slotCost (b : Bool) := if b then 0 else log (Fintype.card g.Token)

theorem bundle_log (B : Bundle g.Token) (b : Bool) :
    log (B.dim b) = slotCost g b + log (B.base b) := by
  cases b
  · rw [Bundle.dim,Nat.cast_mul,log_mul]
    · rfl
    · exact_mod_cast g.token_pos.ne'
    · exact_mod_cast (B.pos _).ne'
  · simp [slotCost,Bundle.dim]

namespace Layout

variable {N : ℕ} (l : Layout N)

theorem dim_log (b : Bool) :
    log (l.B.dim b) = slotCost l.g b + (l.s.K + (l.g.start b : ℝ)) * log 2 := by
  rw [bundle_log,B,log_size (l.boundary_ok b),Int.cast_add]

theorem dim_bound (b : Bool) : log (l.B.dim b) ≤ 2*l.g.w + l.s.K := by
  rw [dim_log]
  apply add_le_add
  · unfold slotCost; split
    · positivity
    · exact token_le l.g
  · have hp : (0:ℝ) ≤ l.s.K + l.g.start b := by exact_mod_cast l.boundary_ok b
    have h : (l.g.start b : ℝ) ≤ 0 := by exact_mod_cast (l.g.start_ok b).2
    linarith [mul_le_mul_of_nonneg_left log_le_one hp]

theorem diff (c : l.g.Case) (b : Bool) :
    log ((l.M c).dim b) - log (l.B.dim b) =
      (4 + (l.g.low c b : ℝ) - l.g.start b) * log 2 := by
  rw [dim_log,bundle_log,M,log_size (l.middle_ok c b)]
  push_cast
  ring

theorem diff_bound (c : l.g.Case) (b : Bool) :
    |log ((l.M c).dim b) - log (l.B.dim b)| ≤ 4 + (l.g.need : ℝ) := by
  rw [diff,abs_mul,abs_of_pos (show 0 < log 2 by linarith [half_log])]
  refine (mul_le_mul_of_nonneg_left log_le_one (abs_nonneg _)).trans ?_
  rw [mul_one]
  have h : |4 + l.g.low c b - l.g.start b| ≤ 4 + l.g.need := by
    have := l.g.start_ok b
    have := l.g.low_ok c b
    rw [abs_le]; omega
  exact_mod_cast h

theorem total_bound (c : l.g.Case) {z : ℝ} (hz : |l.g.Z * log 2 - z| ≤ 1) :
    |(∑ b, (log ((l.M c).dim b) - log (l.B.dim b))) - (if c.1 then -z else z)| ≤ 10 := by
  rw [Fintype.sum_bool, diff, diff]
  simp only [Grid.low,Grid.start,Grid.total,dir,bit]
  rw [abs_le] at hz ⊢
  split <;> split <;> push_cast <;> constructor <;> linarith [log_le_one,half_log]

theorem narrow_bound {t : ℝ} (ht : 0 ≤ t) (hl : 2*t + 4 + l.g.w ≤ l.g.R) :
    log (size l.narrow) ≤ log (l.B.dim false) - t := by
  have hn : 0 ≤ l.narrow := by
    have := l.g.need_ge.trans l.fitsK
    rw [narrow]; omega
  rw [dim_log,log_size hn,narrow,Grid.start]
  push_cast
  have h : 0 ≤ slotCost l.g false := token_log l.g
  have h1 : 0 ≤ (l.g.R : ℝ)-l.g.w-4 := by linarith
  linarith [mul_le_mul_of_nonneg_left half_log h1]

variable {W : Bool → Type*} [∀ i, DecidableEq (W i)]
variable (J : ∀ i, Junction ℚ (W i) N)

theorem ends_count : log (Fintype.card l.Ends) ≤ 1 + 4*l.g.w := by
  have h : (slack l.g.Token : ℝ) ≠ 0 := by exact_mod_cast (slack_pos l.g).ne'
  unfold Ends
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,
    log_mul (by norm_num) h]
  exact add_le_add log_le_one (slack_bound l.g)

theorem tail_small {t : ℝ} (ht : 0 ≤ t) (hl : 2*t + 4 + l.g.w ≤ l.g.R)
    (e : l.Ends) : (l.tailError J e).Small t :=
  piece_small _ _ _ (size_pos _) (l.narrow_bound ht hl) (l.narrow_tails J _ _ _)

include J in
public theorem make {n : ℕ} {z ε T C : ℝ} (hT : 0 < T)
    (hC : 10 ≤ C) (hz : |l.g.Z * log 2 - z| ≤ 1)
    (hd : 2*l.g.w + (l.s.K : ℝ) ≤ C*n^2)
    (hb : 4*(2*(l.g.P : ℝ)+1) ≤ C)
    (hs : 4*(l.g.w : ℝ) ≤ ε*n)
    (hm : 4+(l.g.need:ℝ) ≤ C*n)
    (he : 1 + 4*(l.g.w : ℝ) ≤ n)
    (hl : 2*(T*n) + 4 + l.g.w ≤ l.g.R) :
    Nonempty (OPlan W n z ε T C) := by
  let β := (Fintype.equivFin l.g.Case).symm
  let η := (Fintype.equivFin l.Ends).symm
  refine ⟨{
    u := l.B.dim
    u_pos := l.B.dim_pos l.g.token_pos
    bins := _
    bin := fun b => l.cell J (β b)
    errors := _
    err := fun e => l.tailError J (η e)
    identity := ?_
    u_le := fun i => (l.dim_bound i).trans hd
    bins_le := ?_
    slack_le := fun _ => (slack_bound l.g).trans hs
    shift_le := fun b i => (l.diff_bound (β b) i).trans hm
    total := fun b => (l.total_bound (β b) hz).trans hC
    errors_le := ?_
    small := fun _ => l.tail_small J (by positivity) hl _
  }⟩
  · intro j k a d
    rw [l.plan_eq J j k a d, ← Equiv.sum_comp β, ← Equiv.sum_comp η]
    rfl
  · rw [cases_card]
    push_cast
    exact hb
  · by_cases h : Fintype.card l.Ends = 0
    · simp [h,exp_nonneg]
    exact (log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero h)).mp (l.ends_count.trans he)

end Layout
end OAI.Combinatorics.Langlands.Crossing.Pack
