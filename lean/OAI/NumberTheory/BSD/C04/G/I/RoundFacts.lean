module
public import OAI.NumberTheory.BSD.C04.G.I.Round
public import OAI.NumberTheory.HeckeWeil.Money

/-!
# Round estimates
Import this file and open scoped `Round` to enable the money triggers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.G.Round

open Real
variable {b : GRW} (r : Round b)

attribute [scoped money_unfold] GRW.D eps copies gridN thresh K m sigma lam
attribute [scoped money_add GRW.g] GRW.g_pos
attribute [scoped money_add GRW.R] GRW.R_pos
attribute [scoped money_add GRW.W] GRW.W_pos
attribute [scoped money_add k] k_big data_small
attribute [scoped money_add mu] mu_bounds
attribute [scoped money_add nu] nu_bounds
attribute [scoped money_add d] d_bounds

lemma k_pos : 0 < r.k := by money
lemma mu_pos : 0 < r.mu := by money
lemma nu_pos : 0 < r.nu := by money
lemma d_pos : 0 < r.d := by money

/-! ## Hierarchy -/

lemma k_pow_big_le_n :
    (r.k:ℝ)^ (r.k * 100000:ℕ) ≤ (r.n:ℝ) := by
  money [r.n_def]

lemma k_pow_le_n :
    (r.k:ℝ)^ (1e20:ℝ) ≤ (r.n:ℝ) := by
  money [r.k_pow_big_le_n]

attribute [scoped money_add n] k_pow_le_n

lemma n_pow_le_N :
    (r.n:ℝ)^ (1e20:ℝ) ≤ (r.N:ℝ) := by
  money [r.N_def]

attribute [scoped money_add N] n_pow_le_N

lemma N_pow_le_T :
    (r.N:ℝ)^200 ≤ (r.T:ℝ) := by
  money [r.T_def]

attribute [scoped money_add T] N_pow_le_T

lemma T_sq_le_U :
    (r.T:ℝ)^2 ≤ r.U := by
  unfold U
  money

attribute [scoped money_add U] T_sq_le_U

lemma U_pow_le_exp :
    r.U ^ (1e20:ℝ) ≤ exp ((r.n:ℝ)^3) := by
  unfold U
  money [r.N_def, r.T_def]

lemma U_le_Tpow :
    r.U ≤ (r.T:ℝ) ^ ((r.k:ℝ)^(0.001:ℝ)) := by
  unfold U
  money

lemma q_pos : 0 < r.q := by unfold q; money

lemma q_bound :
    r.q ≤ r.U ^ (-1e20:ℝ) := by
  unfold q
  money [r.U_pow_le_exp]

attribute [scoped money_add U] U_pow_le_exp
attribute [scoped money_add q] q_pos q_bound

lemma n_pos : 0 < r.n := by money
lemma N_pos : 0 < r.N := by money
lemma T_pos : 0 < r.T := by money
lemma U_pos : 0 < r.U := by money
lemma eps_pos : 0 < r.eps := by money
lemma gridN_pos : 0 < r.gridN := by money
lemma copies_pos : 0 < r.copies := by money

instance : NeZero r.k := ⟨r.k_pos.ne'⟩
instance : NeZero r.n := ⟨r.n_pos.ne'⟩
instance : NeZero r.d := ⟨r.d_pos.ne'⟩
instance : NeZero r.gridN := ⟨r.gridN_pos.ne'⟩
instance : NeZero r.copies := ⟨r.copies_pos.ne'⟩

lemma card_J : Fintype.card r.J = r.n ^ b.D := by
  simp [J]

lemma card_J_le :
    (Fintype.card r.J:ℝ) ≤ (r.N:ℝ) ^ (1e-15:ℝ) := by
  rw [r.card_J]
  money [r.N_def]

/-! ## Apertures -/

/-- Maximum scale. -/
def maxScale : ℝ := (r.n:ℝ) ^ (4 * r.n)

lemma maxScale_pow_le :
    r.maxScale ^ b.D ≤ (r.N:ℝ) ^ (1e-15:ℝ) := by
  unfold maxScale
  money [r.N_def]

lemma maxScale_bounds :
    (r.n:ℝ)^(1e20:ℝ) ≤ r.maxScale ∧ r.maxScale ≤ (r.N:ℝ)^(1e-15:ℝ) := by
  unfold maxScale
  money [r.N_def]

attribute [scoped money_add maxScale] maxScale_bounds

lemma scale_bounds (t : Fin r.n) :
    (r.n:ℝ)^4 ≤ r.scale t ∧ r.scale t ≤ r.maxScale := by
  unfold scale maxScale
  money [t.isLt]

attribute [scoped money_add scale] scale_bounds

lemma scale_separation {s t : Fin r.n} (h : s < t) :
    r.scale s * (r.n:ℝ)^4 ≤ r.scale t := by
  change s.val < t.val at h
  unfold scale
  rw [← pow_add]
  exact pow_le_pow_right₀ (by money) (by omega)

lemma aperture_bounds (i : Fin b.D) (t : Fin r.n) :
    (r.n:ℝ)^4 / (r.N:ℝ)^2 ≤ r.aperture i t ∧
    r.aperture i t ≤ r.maxScale / r.N := by
  unfold aperture
  split <;> money

attribute [scoped money_add aperture] aperture_bounds

lemma aperture_separation (i : Fin b.D) {s t : Fin r.n} (h : s < t) :
    r.aperture i s * (r.n:ℝ)^4 ≤ r.aperture i t := by
  unfold aperture
  split <;> money [r.scale_separation h]

section
variable (j : r.J)

lemma ell_eq : r.ell j = r.scale (j 0) / (r.N:ℝ)^2 := by
  simp [ell, aperture]

lemma ap_eq (i : Fin b.g) : r.ap j i = r.scale (j i.succ) / r.N := by
  simp [ap, aperture]

attribute [scoped money_add ell] ell_eq
attribute [scoped money_add ap] ap_eq

lemma ell_pos : 0 < r.ell j := by money
lemma ap_pos (i : Fin b.g) : 0 < r.ap j i := by money

lemma count_zero : r.count 0 = r.T^2 * r.N^4 := by simp [count]
lemma count_succ (i : Fin b.g) : r.count i.succ = r.T^2 * r.N := by simp [count]

lemma count_bounds (i : Fin b.D) :
    r.T^2 * r.N ≤ r.count i ∧ r.count i ≤ r.T^2 * r.N^4 := by
  unfold count
  split <;> money

attribute [scoped money_add count] count_bounds

lemma count_pos (i : Fin b.D) : 0 < r.count i := by money
instance (i : Fin b.D) : NeZero (r.count i) := ⟨(r.count_pos i).ne'⟩

lemma v_zero : r.v j 0 = (r.ell j)^2 / (b.W * (r.d:ℝ)) := by simp [v]
lemma v_succ (i : Fin b.g) : r.v j i.succ = r.ap j i / b.R := by simp [v]

lemma v_bounds (i : Fin b.D) :
    (r.T:ℝ)^2 * (r.n:ℝ)^3 / r.count i ≤ r.v j i ∧
    r.v j i ≤ (r.T:ℝ)^2 * r.maxScale^2 / r.count i := by
  cases i using Fin.cases with
  | zero => rw [v_zero, count_zero]; money
  | succ i => rw [v_succ, count_succ]; money

attribute [scoped money_add v] v_bounds

lemma v_pos (i : Fin b.D) : 0 < r.v j i := by money

lemma vprod_bounds :
    (r.T:ℝ)^(-0.05:ℝ) ≤ r.vprod j ∧ r.vprod j ≤ (r.N:ℝ)^(-1:ℝ) := by
  unfold vprod
  constructor
  · calc
      _ ≤ ∏ _ : Fin b.D, ((r.N:ℝ)^4)⁻¹ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        money [r.T_def]
      _ ≤ _ := Finset.prod_le_prod₀ (by intros; positivity) (by intros; money)
  · calc
      _ ≤ ∏ _ : Fin b.D, (r.N:ℝ)^(-0.99:ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => (r.v_pos j i).le) (by intros; money)
      _ ≤ _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        money

attribute [scoped money_add vprod] vprod_bounds

lemma vprod_pos : 0 < r.vprod j := by money
lemma m_pos : 0 < r.m j := by money
lemma sigma_pos : 0 < r.sigma j := by money
lemma lam_pos : 0 < r.lam j := by money

lemma sigma_sq : r.sigma j ^ 2 = r.nu * r.vprod j := Real.sq_sqrt (by money)

/-! ## Multipliers -/

lemma K_bounds (i : Fin b.D) :
    r.K j i * (r.n:ℝ)^2 ≤ (r.count i:ℝ) ∧ (r.count i:ℝ) ≤ r.K j i * r.maxScale^3 := by money

lemma K_pos (i : Fin b.D) : 0 < r.K j i := by money

/-- Suffix size. -/
def countTail (i : ℕ) : ℕ := ∏ l : Fin b.D with i ≤ l.val, r.count l

private lemma prod_step {M : Type*} [CommMonoid M] (f : Fin b.D → M) (i : Fin b.D) :
    (∏ l : Fin b.D with i.val ≤ l.val, f l) =
      f i * ∏ l : Fin b.D with i.val+1 ≤ l.val, f l := by
  rw [← Finset.prod_insert (by simp)]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  omega

lemma countTail_step (i : Fin b.D) :
    r.countTail i = r.count i * r.countTail (i.val+1) := prod_step _ _

lemma mult_step (i : Fin b.D) :
    r.mult j i = r.K j i * r.mult j (i.val+1) := prod_step _ _

lemma countTail_last : r.countTail b.D = 1 :=
  Finset.prod_eq_one fun i hi => False.elim (i.isLt.not_ge (Finset.mem_filter.mp hi).2)

lemma mult_last : r.mult j b.D = 1 :=
  Finset.prod_eq_one fun i hi => False.elim (i.isLt.not_ge (Finset.mem_filter.mp hi).2)

lemma countTail_zero : r.countTail 0 = ∏ i : Fin b.D, r.count i := by simp [countTail]
lemma mult_zero : r.mult j 0 = ∏ i : Fin b.D, r.K j i := by simp [mult]

lemma countTail_pos (i : ℕ) : 0 < r.countTail i :=
  Finset.prod_pos fun _ _ => r.count_pos _

lemma countTail_le (i : ℕ) : (r.countTail i:ℝ) ≤ r.U^3 := by
  unfold countTail U
  rw [Nat.cast_prod, pow_right_comm]
  calc
    _ ≤ ∏ _l : Fin b.D with i ≤ _l.val, (r.T:ℝ)^3 :=
      Finset.prod_le_prod₀ (by intros; positivity) (by intros; money)
    _ ≤ _ := by
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ (by money)
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))

attribute [scoped money_add countTail] countTail_pos countTail_le

lemma mult_pos (i : ℕ) : 0 < r.mult j i :=
  Finset.prod_pos fun _ _ => r.K_pos j _

lemma one_le_mult (i : ℕ) : 1 ≤ r.mult j i := by
  unfold mult
  exact Finset.one_le_prod₀ (by intros; money)

lemma mult_le (i : ℕ) : r.mult j i ≤ (r.countTail i:ℝ) := by
  unfold mult countTail
  rw [Nat.cast_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => (r.K_pos j _).le) (by intros; money)

lemma countTail_le_mult (i : ℕ) :
    (r.countTail i:ℝ) ≤ r.mult j i * (r.N:ℝ)^(1e-12:ℝ) := by
  unfold countTail
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ l : Fin b.D with i ≤ l.val, (r.K j l * r.maxScale^3) :=
      Finset.prod_le_prod₀ (by intros; positivity) (fun l _ => (r.K_bounds j l).2)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      apply mul_le_mul_of_nonneg_left _ (r.mult_pos j i).le
      apply le_trans (pow_le_pow_right₀ (by money)
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _)))
      rw [pow_right_comm]
      money [r.maxScale_pow_le]

attribute [scoped money_add mult] one_le_mult mult_le countTail_le_mult

end

/-! ## Bin separation and gridding -/

lemma start_bounds (bin : Fin r.n) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    -1 + r.eps ≤ r.start bin u ∧ r.start bin u ≤ -r.eps := by
  unfold start
  constructor
  · money
  · have hb : ((bin:ℕ):ℝ) ≤ r.n - 1 := by money [bin.isLt]
    calc
      _ ≤ -1 + r.eps + (1 - 2*r.eps) * (r.n - 1) * r.eps + 1 * r.eps * (1 - 4*r.eps) := by
        gcongr <;> money
      _ = -r.eps - 2 * r.eps^2 := by
        unfold eps
        have : (r.n:ℝ) ≠ 0 := by money
        field_simp
        ring
      _ ≤ _ := by money

lemma start_sep {bin bin' : Fin r.n} (hb : bin < bin')
    {u u' : ℝ} (h : u ≤ 1) (h' : 0 ≤ u') :
    r.start bin u + 2 * r.eps^2 ≤ r.start bin' u' := by
  change bin.val < bin'.val at hb
  have hb' : ((bin:ℕ):ℝ) + 1 ≤ (bin':ℕ) := by money
  calc
    _ ≤ r.start bin 1 + 2 * r.eps^2 := by
      unfold start
      money
    _ = -1 + r.eps + (1 - 2*r.eps) * (((bin:ℕ):ℝ) + 1) * r.eps := by
      unfold start
      ring
    _ ≤ _ := by unfold start; money

lemma grid_center_bounds (i : r.Grid) :
    0 < (((i:ℕ):ℝ) + 1/2) / r.gridN ∧ (((i:ℕ):ℝ) + 1/2) / r.gridN < 1 := by
  money [i.isLt]

lemma offset_bounds (bin : Fin r.n) (i : r.Grid) :
    -1 + r.eps ≤ r.offset bin i ∧ r.offset bin i ≤ -r.eps := by
  exact r.start_bounds bin (r.grid_center_bounds i).1.le (r.grid_center_bounds i).2.le

attribute [scoped money_add offset] offset_bounds

lemma offset_sep {bin bin' : Fin r.n} (hb : bin < bin') (i j : r.Grid) :
    r.offset bin i + 2 * r.eps^2 ≤ r.offset bin' j :=
  r.start_sep hb (r.grid_center_bounds i).2.le (r.grid_center_bounds j).1.le

lemma offset_sub (bin : Fin r.n) (i j : r.Grid) :
    r.offset bin i - r.offset bin j =
      (((i:ℕ):ℝ) - (j:ℕ)) * r.eps * (1 - 4*r.eps) / r.gridN := by
  unfold offset start
  ring

lemma abs_offset_sub_le (bin : Fin r.n) (i j : r.Grid) :
    |r.offset bin i - r.offset bin j| ≤ r.eps := by
  rw [offset_sub]
  money [i.isLt, j.isLt]

lemma exists_offset_near (bin : Fin r.n) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ∃ i : r.Grid, |r.start bin u - r.offset bin i| ≤ r.eps^6 / (r.T:ℝ)^2 := by
  have hg : 0 < r.gridN := r.gridN_pos
  let n := min ⌊u * r.gridN⌋₊ (r.gridN - 1)
  let i : r.Grid := ⟨n, lt_of_le_of_lt (min_le_right ..) (by omega)⟩
  have h : |u * r.gridN - (((i:ℕ):ℝ) + 1/2)| ≤ 1/2 := by
    change |u * r.gridN - ((n:ℝ) + 1/2)| ≤ 1/2
    money
  use i
  have h' : r.start bin u - r.offset bin i =
      (u * r.gridN - (((i:ℕ):ℝ) + 1/2)) * r.eps * (1 - 4*r.eps) / r.gridN := by
    unfold offset start
    field_simp
    ring
  rw [h']
  money

lemma start_mono (bin : Fin r.n) : Monotone (r.start bin) := by
  intro u u' h
  unfold start
  gcongr <;> money

lemma start_length (bin : Fin r.n) :
    r.start bin 1 - r.start bin 0 = r.eps * (1 - 4*r.eps) := by
  unfold start
  ring

lemma lam_K (j : r.J) (i : Fin b.D) :
    r.v j i * r.sigma j / (r.lam j * r.T) = (r.K j i)⁻¹ := by
  money

end OAI.NumberTheory.BSD.C04.G.Round
