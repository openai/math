module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment.Fourth

/-! # The prime diagonal estimates and detection -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment
open Kernel Matrix Finset Real Filter

public lemma count_terms (L) : #(terms L) ≤ exp (8*L) := by
  rw [terms,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (exp_pos _).le

public lemma energy_nonneg (c s) : 0 ≤ energy c s := by unfold energy; positivity

@[expose] public def atom (R L t) (F : ℝ → ℂ) (c : ℕ → ℂ) (n : ℕ) :=
  c n • B R L t F n

variable {R L t C : ℝ} {F : ℝ → ℂ} {c : ℕ → ℂ}

private lemma support {n i j} (ne : B R L t F n i j ≠ 0) :
    |gap R L t n i j| ≤ 1 / √R := by
  change trim _ _ _ ≠ _ at ne
  exact not_not.mp fun h => ne (_root_.ite_eq_right h)

public lemma support_atom {n i j} (ne : atom R L t F c n i j ≠ 0) :
    |gap R L t n i j| ≤ 1 / √R :=
  support (right_ne_zero_of_mul (a := c n) ne)

private lemma trimmed {s} : Trimmed t s (atom R L t F c) :=
  fun _ _ _ _ => support_atom

variable (hp : 0 ≤ C) (hb : ∀ v, ‖F v‖ ≤ C * phi (R * v))
include hp hb

public lemma norm_atom (n i j) :
    ‖atom R L t F c n i j‖ ≤ C * ‖c n‖ * wave R L t n i j := by
  let v := gap R L t n i j
  rw [mul_comm C,mul_assoc]
  change ‖c n * trim _ _ v‖ ≤ _
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold trim
  split
  · exact hb v
  · rw [norm_zero]; exact mul_nonneg hp (phi_nonneg _)

omit hp hb in
private lemma budget (K : ℝ) (s : Finset ℕ) :
    ∑ n ∈ s, (K * ‖c n‖)^2 ≤ K^2 * energy c s := by
  simp [energy,mul_sum,mul_pow]

private lemma row_est (h : Scale R L) {s} (sub : s ⊆ terms L) :
    hs (∑ n ∈ s, atom R L t F c n) ≤ d R L * (C^2 * energy c s * P) := by
  rw [h.add_squares sub trimmed]
  refine h.second (t := t) (a := fun n _ => (C * ‖c n‖)^2)
    (fun _ => budget ..) (fun _ _ _ => sq_nonneg _) (fun n _ i j => ?_)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_atom hp hb ..) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (sq_le_phi _) (sq_nonneg _)

omit hp in
public lemma tail (h : Scale R L) :
    hs (total R L t F c - ∑ n ∈ terms L, atom R L t F c n) ≤
      d R L * C^2 * (10^12 * P) * (energy c (terms L) / R) := by
  have hr := h.Rpos
  let A n := c n • raw R L t F n - atom R L t F c n
  let K := (1000/√R)^2 * C
  have each (n i j) : ‖A n i j‖^2 ≤ (K * ‖c n‖)^2 * wave R L t n i j := by
    let v := gap R L t n i j
    change ‖c n * F v - c n * trim R F v‖ ^ 2 ≤ (K * ‖c n‖)^2 * phi (R*v)
    have := phi_nonneg (R*v)
    unfold trim
    split_ifs with hv
    · rw [sub_self,norm_zero,zero_pow (by decide)]
      positivity
    · rw [mul_zero,sub_zero,norm_mul]
      refine (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (hb v) (norm_nonneg (c n))) 2).trans ?_
      calc
        _ = (C * ‖c n‖)^2 * phi (R*v) * phi (R*v) := by ring
        _ ≤ (C * ‖c n‖)^2 * (1000/√R)^4 * phi (R*v) := by
          gcongr
          exact h.price_tail (not_le.mp hv).le (by decide)
        _ = _ := by unfold K; ring
  rw [total, ← sum_sub_distrib]
  refine (hs_sum (terms L) A).trans ((mul_le_mul ((count_terms L).trans h.exp8)
    (h.second (a := fun n _ => (K * ‖c n‖)^2)
      (fun _ => budget ..) (fun _ _ _ => sq_nonneg _) (fun n _ => each n))
    (sum_nonneg fun _ _ => hs_nonneg _) hr.le).trans ?_)
  apply le_of_eq
  unfold K
  rw [div_pow,sq_sqrt hr.le]
  field_simp
  ring

omit hp hb

private lemma sub_primes : primes L ⊆ terms L := filter_subset ..

private lemma estimates {lo hi} (h : Scale R L) (hf : Envelope R lo hi C F) (t : ℝ) :
    Estimates R L t lo hi C F where
  disjoint hm hn _ _ ne ne' := h.disjoint hm hn (support ne) (support ne')
  lower := h.lower hf t
  upper := h.upper hf t
  second c := by
    change hs (∑ n ∈ primes L, atom _ _ _ _ c n) = _
    rw [h.add_squares sub_primes trimmed]
    exact sum_congr rfl fun _ _ => hs_smul ..
  fourth c := by
    have := energy_nonneg c (primes L)
    refine (h.fourth sub_primes (show Trimmed t _ (atom R L t F c) from trimmed)
      (fun _ hm _ hn ne => (Nat.coprime_primes (mem_filter.mp hm).2 (mem_filter.mp hn).2).mpr ne)
      (K := C^2 * energy c (primes L)) (by positivity)
      (a := fun n _ => C * ‖c n‖) (b := fun n _ => C * ‖c n‖)
      (fun _ => budget ..) (fun _ _ => norm_atom hf.C_nonneg hf.bound _)
      (fun _ => budget ..) (fun _ _ => norm_atom hf.C_nonneg hf.bound _)).trans_eq ?_
    ring
  error c := by
    let A := atom R L t F c
    have e : core R L t F c + ∑ n ∈ rest L, A n = ∑ n ∈ terms L, A n :=
      sum_filter_add_sum_filter_not _ Nat.Prime _
    rw [eq_sub_of_add_eq e, sub_sub_eq_add_sub,add_sub_right_comm]
    refine (hs_add ..).trans ((mul_le_mul_of_nonneg_left (add_le_add
      (tail hf.bound h) (row_est (s := rest L) hf.C_nonneg hf.bound h (filter_subset ..))) (by norm_num)).trans ?_)
    have hr := h.Rpos
    have := P_pos
    have := energy_nonneg c (terms L)
    have := energy_nonneg c (rest L)
    unfold fee
    linarith [show 0 ≤ d R L * C^2 * P * (energy c (terms L) / R) by positivity,
      show 0 ≤ d R L * C^2 * P * energy c (rest L) by positivity]

private lemma nil (h : Scale R L) :
    (core R L 0 F c).trace = 0 ∧ (core R L 0 F c * core R L 0 F c).trace = 0 := by
  have hr := h.Rpos
  have small : 1 / √R < 1/2 := by
    gcongr
    linarith [h.exp50,h.len, add_one_le_exp (50*L)]
  have van i j (hij : u R L i ≤ u R L j) : core R L 0 F c i j = 0 := by
    rw [core,Matrix.sum_apply]
    refine sum_eq_zero fun n hn => not_not.mp fun ne => ?_
    have sep := (abs_le.mp (support_atom (ne := ne))).2
    unfold gap at sep
    have bound : 1/2 ≤ log n := by
      have two : (2:ℝ) ≤ n := by exact_mod_cast (mem_filter.mp hn).2.two_le
      refine le_trans ?_ (log_le_log (by norm_num) two)
      have := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
      rw [log_inv] at this
      linarith
    linarith
  refine ⟨sum_eq_zero fun i _ => van i i le_rfl, sum_eq_zero fun i _ => ?_⟩
  rw [diag_apply,Matrix.mul_apply]
  refine sum_eq_zero fun j _ => ?_
  rcases le_total (u R L i) (u R L j) with h|h <;> simp [van _ _ h]

private lemma signal (h : Scale R L) (est : Estimates R L t (1/2) 1 1 F)
    (hf : fee / √R ≤ 1/4) :
    d R L * energy c (band L t) / 16 ≤ hs (core R L t F c) := by
  rw [est.second,energy,mul_sum,sum_div]
  refine le_trans (b := ∑ n ∈ band L t, ‖c n‖^2 * hs (B R L t F n))
    (sum_le_sum fun n hn => ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun _ _ _ => mul_nonneg (sq_nonneg _) (hs_nonneg _)))
  have ht : 1/2 ≤ tri ((log n - t) / L) := by
    apply le_max_of_le_left
    rw [abs_div,abs_of_pos h.Lpos,le_sub_iff_add_le', ← le_sub_iff_add_le,
      div_le_iff₀ h.Lpos]
    linarith [(mem_filter.mp hn).2]
  have bound : (d R L:ℝ)/16 ≤ hs (B R L t F n) := by
    calc
      _ = d R L * (1/2)^2 * (1/4:ℝ) := by ring
      _ ≤ _ := by
        refine le_trans ?_ (est.lower n)
        gcongr
        nlinarith [one_le_Q]
  rw [mul_comm (d R L:ℝ),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left bound (sq_nonneg _)

private theorem detect (K : ℝ) (hK : 1 ≤ K) : ∃ ε > 0, ∀ᶠ L in atTop, Detects K ε L := by
  have kp : 0 < K := by linarith
  have p := P_pos
  have fp : 0 < fee := by unfold fee; positivity
  obtain ⟨ε,hε,go⟩ := force (a := 1/(16*K)) (by positivity) (2*P^4*K^2)
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (4*fee),
    eventually_ge_atTop (fee * (K + 2*K) / ε^2)] with L hL hf he
  intro R hR t F c hi lo pep restb bandb
  have h : Scale R L := ⟨hL,hR⟩
  have lp := h.Lpos
  have rp := h.Rpos
  have lr : L ≤ √R := by linarith [h.exp50, add_one_le_exp (50*L)]
  have fee_le : fee / √R ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have e := estimates h (lo := 1/2) (hi := 1) (C := 1) (F := F)
    ⟨by norm_num,zero_le_one,zero_le_one, by simpa,
      fun v hv => by rw [one_div, ← div_eq_inv_mul]; exact lo v hv,
      fun v _ => by rw [one_mul]; exact hi v⟩ t
  specialize go (A := core R L t F c) (X := total R L t F c) lp
  rw [Fintype.card_fin] at go
  refine @go ?_ ?_ ?_ (t = 0) (fun e => by rw [e]; exact nil h)
  · calc
      _ = d R L * (L^2 / K) / 16 := by field_simp
      _ ≤ _ := by
        refine le_trans ?_ (signal h e fee_le)
        gcongr
        exact (div_le_iff₀' kp).mpr bandb
  · refine (e.fourth c).trans ?_
    calc
      _ ≤ 2*d R L * (1*P)^4 * (K*L^2)^2 := by
        have := energy_nonneg c (primes L)
        gcongr
      _ = _ := by ring
  · have en : energy c (terms L) / R ≤ 2*K := by
      apply (div_le_iff₀ rp).mpr
      have : energy c (terms L) = energy c (primes L) + energy c (rest L) :=
        (sum_filter_add_sum_filter_not ..).symm
      rw [this, two_mul, add_mul]
      refine add_le_add (pep.trans ?_) (restb.trans (le_mul_of_one_le_right kp.le h.large))
      gcongr
      nlinarith [sq_sqrt rp.le]
    refine (e.error c).trans ?_
    rw [one_pow,mul_one,mul_assoc, mul_comm (ε^2), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (mul_le_mul_of_nonneg_left (add_le_add restb en) fp.le).trans ?_
    exact (div_le_iff₀' (by positivity)).mp (he.trans (by nlinarith))

public theorem diagonals_impl : Diagonals :=
  ⟨poisson,poisson_sq,one_le_Q,Q_le_P,estimates,detect⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment
