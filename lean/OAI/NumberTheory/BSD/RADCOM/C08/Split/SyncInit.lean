module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Sync
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.SyncQuad

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split.Exchange

open Filter

/-- Threshold for eligible rows. -/
structure Threshold where
  val : ℝ
  pos : 0 < val
  small : 2*val ≤ 1/512

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
  [NormedAlgebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A]

set_option linter.unusedSectionVars false

/-! ### The rectangle defect and scores -/

def rect (i j k l : ℕ) (t : Grid (unitary A)) : ℝ :=
  dist (link i j k t) (link i j l t)

def row1 (i j k : ℕ) (t : Grid (unitary A)) : ℝ :=
  avg fun l => rect i j k l t

def row2 (i j : ℕ) (t : Grid (unitary A)) : ℝ :=
  avg fun k => row1 i j k t

def score (i : ℕ) (t : Grid (unitary A)) : ℝ :=
  avg fun j => row2 i j t

theorem dist_unit_le (a b : unitary A) : dist a b ≤ 2 := by
  change dist (a:A) b ≤ 2
  rw [dist_eq_norm]
  exact (norm_sub_le ..).trans ((add_le_add (norm_unit a) (norm_unit b)).trans (by norm_num))

theorem u_dist_left (a b c : unitary A) : dist (a*b) (a*c) = dist b c := by
  change dist ((a:A) * b) ((a:A) * c) = dist (b:A) c
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, CStarRing.norm_coe_unitary_mul]

theorem u_dist_right (a b c : unitary A) : dist (a*c) (b*c) = dist a b := by
  change dist ((a:A) * c) ((b:A) * c) = dist (a:A) b
  rw [dist_eq_norm, dist_eq_norm, ← sub_mul, CStarRing.norm_mul_coe_unitary]

theorem rect_eq (t : Grid (unitary A)) (i j k l : ℕ) :
    rect i j k l t = dist ((t (i,k))⁻¹ * t (i,l)) ((t (j,k))⁻¹ * t (j,l)) := by
  unfold rect link
  rw [← u_dist_left ((t (i,k))⁻¹), ← u_dist_right _ _ (t (j,l))]
  simp [mul_assoc, dist_comm]

section
variable (t : Grid (unitary A))

theorem norm_rect (i j k l : ℕ) : ‖rect i j k l t‖ ≤ 2 := by
  rw [rect, Real.norm_of_nonneg dist_nonneg]
  exact dist_unit_le ..

theorem norm_row1 (i j k : ℕ) : ‖row1 i j k t‖ ≤ 2 :=
  norm_avg_le (norm_rect t i j k)

theorem norm_row2 (i j : ℕ) : ‖row2 i j t‖ ≤ 2 :=
  norm_avg_le (norm_row1 t i j)

theorem norm_score (i : ℕ) : ‖score i t‖ ≤ 2 :=
  norm_avg_le (norm_row2 t i)

theorem has_row1 (i j k : ℕ) : HasAvg (fun l => rect i j k l t) (row1 i j k t) :=
  hasAvg (norm_rect t i j k)

theorem has_row2 (i j : ℕ) : HasAvg (fun k => row1 i j k t) (row2 i j t) :=
  hasAvg (norm_row1 t i j)

theorem has_score (i : ℕ) : HasAvg (fun j => row2 i j t) (score i t) :=
  hasAvg (norm_row2 t i)

theorem row1_nonneg (i j k : ℕ) : 0 ≤ row1 i j k t :=
  (hasAvg_const 0).le (has_row1 ..) (fun _ => dist_nonneg)

theorem score_nonneg (i : ℕ) : 0 ≤ score i t :=
  (hasAvg_const 0).le (has_score ..) fun _ =>
    (hasAvg_const 0).le (has_row2 ..) (fun _ => row1_nonneg ..)

theorem row2_le (i j : ℕ) : row2 i j t ≤ score i t + score j t := by
  refine (hasAvg_const _).le ((has_score t i).add (has_score t j)) fun p => ?_
  refine (has_row2 ..).le ((has_row2 ..).add (has_row2 ..)) fun k => ?_
  refine (has_row1 ..).le ((has_row1 ..).add (has_row1 ..)) fun l => ?_
  rw [rect_eq, rect_eq, rect_eq]
  exact dist_triangle_right _ _ _

end

/-! ### The initial kernel -/

def initial (t : Grid (unitary A)) (i j : ℕ) : A :=
  avg fun k => (link i j k t).val

section
variable (t : Grid (unitary A))

theorem norm_initial (i j : ℕ) : ‖initial t i j‖ ≤ 1 :=
  norm_avg_le (fun _ => norm_unit _)

theorem has_initial (i j : ℕ) :
    HasAvg (fun k => (link i j k t).val) (initial t i j) :=
  hasAvg (fun _ => norm_unit _)

theorem initial_star (i j : ℕ) : star (initial t i j) = initial t j i := by
  refine HasAvgOn.unique ((has_initial t i j).map_star.congr ?_) (has_initial ..)
  intro k _
  change ((link i j k t)⁻¹ : unitary A).val = _
  rw [link, mul_inv_rev, inv_inv]
  rfl

theorem initial_diag (i : ℕ) : initial t i i = 1 := by
  simpa [initial, link] using avg_const (1:A)

theorem initial_close (i j k : ℕ) : ‖(link i j k t).val - initial t i j‖ ≤ row1 i j k t :=
  ((hasAvg_const _).sub (has_initial ..)).norm_le (has_row1 ..)
    (fun _ => by rw [← dist_eq_norm]; exact le_rfl)

theorem initial_defect (i j k : ℕ) :
    ‖initial t i k - initial t i j * initial t j k‖ ≤ row2 i j t := by
  refine ((has_initial ..).sub ((has_initial ..).left _)).norm_le (has_row2 ..) fun p => ?_
  have he : (link i k p t).val = (link i j p t).val * (link j k p t).val :=
    congrArg Subtype.val (by simp [link, mul_assoc] :
      link i k p t = link i j p t * link j k p t)
  rw [he, ← sub_mul, CStarRing.norm_mul_coe_unitary]
  exact initial_close ..

end

/-! ### Eligible/good rows and corrected cocycle -/

variable (r : Threshold)

def eligible (i : ℕ) (t : Grid (unitary A)) : Bool :=
  decide (score i t ≤ r.val)

def freq (t : Grid (unitary A)) : ℝ :=
  density (eligible r · t)

def good (t : Grid (unitary A)) (i : ℕ) : Bool :=
  if 0 < freq r t then eligible r i t else false

section
variable (t : Grid (unitary A))

theorem good_iff (i : ℕ) : good r t i ↔ 0 < freq r t ∧ score i t ≤ r.val := by
  simp [good, eligible]

theorem initial_near : Near (good r t) (initial t) (2*r.val) := by
  have hd : 0 ≤ 2*r.val := mul_nonneg (by norm_num) r.pos.le
  refine ⟨?_, hd, r.small, fun _ _ => initial_star .., fun _ => ?_, ?_⟩
  · intro i hi
    have hf := ((good_iff ..).mp hi).1
    rw [show good r t = (eligible r · t) from funext fun j => ite_eq_left hf]
    exact hf
  · rwa [initial_diag, sub_self, norm_zero]
  · intro i j k hi hj _
    rw [two_mul]
    exact (initial_defect ..).trans ((row2_le ..).trans
      (add_le_add ((good_iff ..).mp hi).2 ((good_iff ..).mp hj).2))

theorem norm_freq : ‖freq r t‖ ≤ 1 :=
  norm_avg_le (fun _ => norm_bit _)

theorem fail_bound (i : ℕ) : 1 - bit (eligible r i t) ≤ score i t / r.val := by
  apply (le_div_iff₀ r.pos).mpr
  by_cases hi : score i t ≤ r.val
  · simpa [bit, eligible, hi] using score_nonneg t i
  · simpa [bit, eligible, hi] using le_of_not_ge hi

theorem bad_bound (i : ℕ) :
    1 - bit (good r t i) ≤ (1 - bit (eligible r i t)) + (1 - freq r t) := by
  by_cases hf : 0 < freq r t
  · rw [good, ite_eq_left hf]
    have hu : freq r t ≤ 1 := (le_abs_self _).trans (norm_freq ..)
    linarith
  · linarith only [hf, (bit_mem (good r t i)).1, (bit_mem (eligible r i t)).2]
end

def corrected (i j : ℕ) (t : Grid (unitary A)) : unitary A :=
  ⟨fixed (good r t) (initial t) i j, (initial_near ..).fixed_unitary ..⟩

section
variable (t : Grid (unitary A))

theorem corrected_cocycle {i j k : ℕ}
    (hi : good r t i) (hj : good r t j) (hk : good r t k) :
    corrected r i j t * corrected r j k t = corrected r i k t :=
  Subtype.ext ((initial_near ..).fixed_cocycle hi hj hk).symm

theorem corrected_off {i j : ℕ} (h : ¬ (good r t i ∧ good r t j)) :
    corrected r i j t = 1 :=
  Subtype.ext (tendsto_iter_out h).limUnder_eq

theorem corrected_close (i j k : ℕ) :
    dist (corrected r i j t) (link i j k t) ≤
      40*r.val + row1 i j k t + 2*((1-bit (good r t i))+(1-bit (good r t j))) := by
  by_cases h : good r t i ∧ good r t j
  · change dist (fixed _ _ _ _) _ ≤ _
    rw [dist_eq_norm]
    exact (via ((initial_near ..).fixed_close h.1 h.2)
      ((norm_sub_rev ..).trans_le (initial_close ..))).trans_eq (by
        rw [h.1, h.2]; change _ = _ + 2*((1-1)+(1-1)); ring)
  · refine (dist_unit_le ..).trans ?_
    have ho (b c : Bool) (h : ¬ (b ∧ c)) : 1 ≤ (1-bit b)+(1-bit c) := by
      cases b <;> cases c <;> norm_num [bit] at *
    linarith only [ho _ _ h, r.pos, row1_nonneg t i j k]

end

/-! ### Equivariance under finitary permutations -/

variable {p q : Equiv.Perm ℕ}

theorem link_shift (t : Grid (unitary A)) (i j k : ℕ) :
    link i j k (shift p q t) = link (p i) (p j) (q k) t := rfl

theorem rect_shift (t : Grid (unitary A)) (i j k l : ℕ) :
    rect i j k l (shift p q t) = rect (p i) (p j) (q k) (q l) t := rfl

theorem row1_shift (hq : FinPerm q) (t : Grid (unitary A)) (i j k : ℕ) :
    row1 i j k (shift p q t) = row1 (p i) (p j) (q k) t :=
  avg_congr (by filter_upwards [hq] with l hl; rw [rect_shift, hl]; rfl)

theorem row2_shift (hq : FinPerm q) (t : Grid (unitary A)) (i j : ℕ) :
    row2 i j (shift p q t) = row2 (p i) (p j) t :=
  avg_congr (by filter_upwards [hq] with k hk; rw [row1_shift hq, hk]; rfl)

theorem initial_shift (hq : FinPerm q) (t : Grid (unitary A)) (i j : ℕ) :
    initial (shift p q t) i j = initial t (p i) (p j) :=
  avg_congr (by filter_upwards [hq] with k hk; rw [link_shift, hk]; rfl)

variable (hp : FinPerm p) (hq : FinPerm q) (t : Grid (unitary A))
include hp hq

theorem score_shift (i : ℕ) : score i (shift p q t) = score (p i) t :=
  avg_congr (by filter_upwards [hp] with j hj; rw [row2_shift hq, hj]; rfl)

theorem eligible_shift (i : ℕ) :
    eligible r i (shift p q t) = eligible r (p i) t := by
  rw [eligible, eligible, score_shift hp hq]

theorem freq_shift : freq r (shift p q t) = freq r t :=
  avg_congr (by filter_upwards [hp] with i hi; rw [eligible_shift r hp hq, hi]; rfl)

theorem good_shift (i : ℕ) : good r (shift p q t) i = good r t (p i) := by
  rw [good, good, freq_shift r hp hq, eligible_shift r hp hq]

theorem iter_shift (n i j : ℕ) :
    iter (good r (shift p q t)) (initial (shift p q t)) n i j =
      iter (good r t) (initial t) n (p i) (p j) :=
  iter_eq hp (good_shift r hp hq t) (initial_shift hq t) n i j

theorem corrected_shift (i j : ℕ) :
    corrected r i j (shift p q t) = corrected r (p i) (p j) t := by
  apply Subtype.ext
  simp only [corrected, fixed, iter_shift r hp hq]

end OAI.NumberTheory.BSD.RADCOM.Split.Exchange
