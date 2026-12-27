module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.TSec.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Rest


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open Classical

variable {Q : Pencil} {x : Q.Point}

private lemma tip_le (hx : x ∈ Low Q) (v : AbsPlace) (m : Q.Mon) :
    v.abs (tip Q x m) ≤ (if v.IsArch then (2:ℝ)^m.x else 1) * v.abs (Q.g0 x m.gen) := by
  have : tip Q x m = Q.g0 x m.gen * Q.x0 x ^ m.x * Q.y0 x ^ m.y := by
    simp [tip,PencilData.term,Pencil.x0,Pencil.y0,Pencil.g0]
  rw [this,hx.1,one_pow,mul_one,map_mul,map_pow,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (v.abs.nonneg _)
  have := pow_le_pow_left₀ (v.abs.nonneg _) (hx.2 v) m.x
  split_ifs at * <;> simpa

lemma generator_bound (Q : Pencil) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ x ∈ Low Q, ∀ (v : AbsPlace) g,
      v.abs (Q.g0 x g) ≤ if v.IsArch then B else 1 := by
  choose r hr using fun (g : Q.Gen) (m) =>
    (AbsPlace.finite_range_abs (Q.table g g m)).bddAbove
  let b g := ∑ m ∈ (Q.table g g).support, r g m * (2:ℝ)^m.x
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  refine ⟨max 1 B,le_max_left .., fun x hx v m => ?_⟩
  obtain ⟨g,-,hg⟩ := Finset.exists_max_image Finset.univ (fun g => v.abs (Q.g0 x g)) Finset.univ_nonempty
  let R := v.abs (Q.g0 x g)
  have hR : 1 ≤ R := by simpa [R,Pencil.g0,Q.good.gen_unit] using hg Q.unit (Finset.mem_univ _)
  have hm (m : Q.Mon) : v.abs (tip Q x m) ≤ (if v.IsArch then (2:ℝ)^m.x else 1) * R :=
    (tip_le hx v m).trans (mul_le_mul_of_nonneg_left (hg _ (Finset.mem_univ _)) (by split <;> positivity))
  refine (hg m (Finset.mem_univ _)).trans ((mul_le_mul_iff_left₀ (zero_lt_one.trans_le hR)).mp ?_)
  have key : R * R = v.abs (∑ m ∈ (Q.table g g).support, Q.table g g m * tip Q x m) := by
    have h := congrArg PowerSeries.constantCoeff (Q.good.expansion_table x g g)
    simp [PencilData.expansion,Finsupp.linearCombination_apply,Finsupp.sum] at h
    simp [tip,h,R,Pencil.g0]
  rw [key]
  by_cases hv : v.IsArch
  · rw [_root_.ite_eq_left hv]
    calc
      _ ≤ b g * R := by
        apply (v.abs.sum_le ..).trans
        rw [show b g = _ from rfl, Finset.sum_mul]
        refine Finset.sum_le_sum fun m _ => ?_
        have hb := hr g m (Set.mem_range_self v)
        rw [map_mul,mul_assoc]
        exact mul_le_mul hb (by simpa [hv] using hm m) (v.abs.nonneg _) ((v.abs.nonneg _).trans hb)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((hB (Set.mem_range_self g)).trans (le_max_right ..)) (v.abs.nonneg _)
  · rw [_root_.ite_eq_right hv]
    refine AbsPlace.abs_sum_le_of_not_isArch hv
      (mul_nonneg zero_le_one (v.abs.nonneg _)) (fun m _ => ?_)
    rw [map_mul]
    exact mul_le_mul (AbsPlace.abs_le_one hv (Q.good.table_integral ..))
      (by simpa [hv] using hm m) (v.abs.nonneg _) zero_le_one

lemma tip_bound (Q : Pencil) (m : Q.Mon) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ x ∈ Low Q, ∀ v : AbsPlace,
      v.abs (tip Q x m) ≤ if v.IsArch then B else 1 := by
  obtain ⟨B,hB,h⟩ := generator_bound Q
  refine ⟨(2:ℝ)^m.x * B,one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hB,
    fun x hx v => (tip_le hx v m).trans ?_⟩
  have := h x hx v m.gen
  split_ifs at *
  · exact mul_le_mul_of_nonneg_left this (by positivity)
  · simpa

section

variable {K : Type} [Fintype K] {P : K → Pencil} {x : Pt P} {S : Finset K}
variable {v : AbsPlace}

lemma norm_pow (v) (s : Sec P) (n : ℕ) : norm v (s^n) ≤ norm v s ^ n := by
  induction n with
  | zero => simpa using norm_one (P:=P) v
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (norm_mul ..).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg ..))

lemma norm_pad (v) (d) (S) : norm v (pad P d S) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simpa [pad] using norm_one (P:=P) v
  | insert i S hi ih =>
    rw [pad,Finset.prod_insert hi]
    apply (norm_mul ..).trans
    refine (mul_le_of_le_one_left (norm_nonneg ..) ?_).trans ih
    exact (norm_pow ..).trans (pow_le_one₀ (norm_nonneg ..) (norm_Y ..))

lemma norm_sub_max (hv : ¬ v.IsArch) (s t : Sec P) :
    norm v (s-t) ≤ max (norm v s) (norm v t) := by
  rw [sub_eq_add_neg]
  exact (norm_max hv _ _).trans (max_le_max le_rfl (by simpa using norm_smul v (-1) t))

lemma norm_sum_finite {ι : Type*} (hv : ¬ v.IsArch) (f : ι → Sec P) (A : Finset ι) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i, norm v (f i) ≤ b) : norm v (∑ i ∈ A, f i) ≤ b := by
  induction A using Finset.induction_on with
  | empty => simpa using hb
  | insert i A hi ih =>
    rw [Finset.sum_insert hi]
    exact (norm_max hv _ _).trans (max_le (h i) ih)

variable [DecidableEq K]

lemma norm_rest_finite (hv : ¬ v.IsArch) (hx : ∀ i ∈ S, x i ∈ Low (P i)) (s : Sec P) :
    norm v (rest S x s) ≤ norm v s := by
  conv_lhs => rw [← s.sum_ofMon,map_sum]
  refine norm_sum_finite hv _ _ (norm_nonneg ..) (fun m => ?_)
  rw [map_smul,rest_ofMon]
  apply (norm_smul ..).trans
  refine le_trans (mul_le_of_le_one_right (v.abs.nonneg _) ?_) (coeff_le_norm ..)
  apply (norm_smul ..).trans
  refine (mul_le_of_le_one_left (norm_nonneg ..) ?_).trans (norm_entire hv (Sec.entire_ofMon P _))
  rw [map_prod]
  refine Finset.prod_le_one₀ (fun _ _ => v.abs.nonneg _) (fun i hi => ?_)
  simpa [hv] using (tip_bound (P i) (m i)).choose_spec.2 _ (hx i hi) v

theorem arch_const_exists (s : Sec P) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (v : AbsPlace), v.IsArch → ∀ (S) (x : Pt P),
      (∀ i ∈ S, x i ∈ Low (P i)) →
        norm v (rest S x s) ≤ norm v s * C := by
  have bound i : ∃ B : ℝ, 1 ≤ B ∧ ∀ m ∈ s.support, ∀ x ∈ Low (P i), ∀ v : AbsPlace,
      v.IsArch → v.abs (tip (P i) x (m i)) ≤ B := by
    choose B hB h using tip_bound (P i)
    let f (m : ↥s.support) := B (m.1 i)
    obtain ⟨b,hb⟩ := (Set.finite_range f).bddAbove
    refine ⟨max 1 b,le_max_left .., fun m hm x hx v hv => ?_⟩
    exact (h (m i) x hx v).trans (by
      rw [_root_.ite_eq_left hv]; exact le_max_of_le_right (hb (Set.mem_range_self (⟨m,hm⟩ : ↥s.support))))
  choose B hB gB using bound
  let R := ∏ i, B i
  have hR : 1 ≤ R := Finset.one_le_prod₀ (fun _ _ => hB _)
  have hC := one_le_mul_of_one_le_of_one_le hR (one_le_cap P)
  refine ⟨_, hC, fun v hv S x hx => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_coeff_le hv s) (zero_le_one.trans hC))
  conv_lhs => rw [← s.sum_ofMon,map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum ..).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [map_smul,rest_ofMon]
  apply (norm_smul ..).trans
  refine mul_le_mul_of_nonneg_left ?_ (v.abs.nonneg _)
  apply (norm_smul ..).trans
  refine mul_le_mul ?_ (norm_ofMon ..) (norm_nonneg ..) (zero_le_one.trans hR)
  rw [map_prod]
  calc
    _ ≤ ∏ i ∈ S, B i :=
      Finset.prod_le_prod₀ (fun _ _ => v.abs.nonneg _)
        (fun i hi => gB i m hm _ (hx i hi) v hv)
    _ ≤ R := Finset.prod_le_prod_of_subset_of_one_le₀
      (Finset.subset_univ S) (fun _ _ => zero_le_one.trans (hB _)) (fun _ _ _ => hB _)


def pieces (K : Type) [Fintype K] : ℝ := Fintype.card K + 1

lemma one_le_pieces (K : Type) [Fintype K] : 1 ≤ pieces K := by simp [pieces]
lemma pieces_pos (K : Type) [Fintype K] : 0 < pieces K :=
  zero_lt_one.trans_le (one_le_pieces K)

variable (σ : TSec P)

def overhead :=
  Real.log (2 * (arch_const_exists σ.s).choose * pieces K)

lemma overhead_base :
    1 ≤ 2 * (arch_const_exists σ.s).choose * pieces K :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by norm_num) (arch_const_exists σ.s).choose_spec.1) (one_le_pieces K)

lemma overhead_nonneg : 0 ≤ overhead σ :=
  Real.log_nonneg (overhead_base σ)


/-- Raw cost. -/
def coarse := mass σ.s + overhead σ

lemma height_le_coarse : σ.height ≤ coarse σ :=
  σ.height_le_mass.trans (le_add_of_nonneg_right (overhead_nonneg _))

lemma coarse_nonneg : 0 ≤ coarse σ :=
  σ.height_nonneg.trans (height_le_coarse σ)

lemma norm_arch_height (hv : v.IsArch) :
    norm v σ.s ≤ Real.exp (coarse σ) :=
  (norm_le_mass hv _).trans (Real.exp_le_exp.mpr
    (le_add_of_nonneg_right (overhead_nonneg σ)))

lemma norm_rest_arch (hv : v.IsArch) (hx : ∀ i ∈ S, x i ∈ Low (P i)) :
    norm v (rest S x σ.s) ≤ (pieces K)⁻¹ / 2 * Real.exp (coarse σ) := by
  calc
    _ ≤ Real.exp (mass σ.s) * (arch_const_exists σ.s).choose :=
      ((arch_const_exists σ.s).choose_spec.2 v hv _ _ hx).trans
        (mul_le_mul_of_nonneg_right (norm_le_mass hv _)
          (zero_le_one.trans (arch_const_exists σ.s).choose_spec.1))
    _ = _ := by
      change _ = _ * Real.exp (mass σ.s + overhead σ)
      rw [Real.exp_add,overhead,Real.exp_log (zero_lt_one.trans_le (overhead_base σ))]
      have := pieces_pos K
      field_simp

lemma norm_fill_le (v) (x : Pt P) (s : Sec P) (d) (S) :
    norm v (fill s d S x) ≤ norm v (rest S x s) :=
  (norm_mul ..).trans (mul_le_of_le_one_right (norm_nonneg ..) (norm_pad ..))

lemma norm_fill_arch (hv : v.IsArch) (hx : ∀ i ∈ S, x i ∈ Low (P i)) (d) :
    norm v (fill σ.s d S x) ≤ (pieces K)⁻¹ / 2 * Real.exp (coarse σ) :=
  (norm_fill_le ..).trans (norm_rest_arch σ hv hx)

lemma norm_fill_finite (hv : ¬ v.IsArch) (hx : ∀ i ∈ S, x i ∈ Low (P i)) (d) :
    norm v (fill σ.s d S x) ≤ 1 :=
  (norm_fill_le ..).trans ((norm_rest_finite hv hx _).trans (norm_entire hv σ.entire))

lemma norm_rest_all (v) (x : Pt P) (s : Sec P) :
    norm v (rest Finset.univ x s) = v.abs (ptEval x s) := by
  rw [rest_all, ← Algebra.algebraMap_eq_smul_one,norm_scalar]

lemma norm_fill_all (v) (x : Pt P) (s : Sec P) (d) :
    norm v (fill s d Finset.univ x) ≤ v.abs (ptEval x s) := by
  rw [← norm_rest_all]; exact norm_fill_le ..

lemma fits_ptEval (hx : ∀ i, x i ∈ Low (P i)) :
    ((coarse σ) • Pole.H).Fits (ptEval x σ.s) := by
  intro v
  rw [← norm_rest_all,Pole.smul_apply,Pole.H_inl]
  split
  next h =>
    rw [mul_one]
    refine (norm_rest_arch σ h (fun i _ => hx i)).trans (mul_le_of_le_one_left (Real.exp_nonneg _) ?_)
    linarith [inv_le_one_of_one_le₀ (one_le_pieces K)]
  next h =>
    rw [mul_zero,Real.exp_zero]
    exact (norm_rest_finite h (fun i _ => hx i) _).trans (norm_entire h σ.entire)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
