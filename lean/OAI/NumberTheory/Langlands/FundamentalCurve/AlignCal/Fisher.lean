module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.FisherCut

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

noncomputable section

open Filter Topology

namespace Fisher
variable {I : Type*} [Fintype I]
open scoped Classical

/-- One record. The weight may be zero. The functions can be extended outside
the cube arbitrarily continuously (e.g. by clamping). -/
structure Row (I : Type*) [Fintype I] where
  v : I → ℝ
  sq : ∀ i, v i ^ 2 ≤ 1
  /-- weight -/
  w : (I → ℝ) → ℝ
  /-- score discrepancy -/
  f : (I → ℝ) → ℝ
  /-- directional location score from weight alone -/
  loc : (I → ℝ) → ℝ
  cost : (I → ℝ) → ℝ
  cw : Continuous w
  cf : Continuous f
  cl : Continuous loc
  wn : ∀ x, 0 ≤ w x
  cn : ∀ x, core x → 0 ≤ cost x
  df : ∀ x, core x → Dini (fun t : ℝ => f (x + t • v)) (-cost x)
  dw : ∀ x, core x → Dir w x v (w x * loc x)
  dl : ∀ x, core x → ∃ a : ℝ, 0 ≤ a ∧ Dir loc x v a

lemma cont_D_sq (i : I) :
    Continuous (fun x : I → ℝ => D x * (b (x i)) ^ 2) := by
  simp_rw [D, ← mul_pow]
  exact (cont_ψ_b i).pow 2

def pack (v : I → ℝ) (f bound major : (I → ℝ) → ℝ)
    (cf : Continuous (fun x => ψ x * f x))
    (cm : Continuous (fun x => D x * major x))

    (le : ∀ x, core x → bound x ≤ major x)
    (d : ∀ x, core x → Dini (fun t : ℝ =>
      D (x + t • v) * f (x + t • v)) (D x * bound x)) :
    Flux (I → ℝ) where
  v := v
  f x := D x * f x
  bound x := D x * bound x
  cont := by
    simp_rw [D, pow_two, mul_assoc]
    exact cont_ψ.mul cf
  support := support (fun x hx => by simp [D_out hx])
  upper := by
    have hs : HasCompactSupport (fun x => D x * major x) :=
      support (fun x hx => by simp [D_out hx])
    obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous cm
    refine ⟨B, fun x => le_trans ?_ (le_trans (le_abs_self _) (hB x))⟩
    by_cases h : core x
    · exact mul_le_mul_of_nonneg_left (le x h) (D_nonneg _)
    · simp [D_out h]
  dini x := by
    by_cases h : core x
    · exact d x h
    rw [D_out h, zero_mul]
    apply Dini.of_deriv
    have hc : Continuous (fun t : ℝ => ψ (x + t • v) * f (x + t • v)) :=
      cf.comp (by fun_prop)
    simpa only [ψ_out h, zero_mul, D, pow_two, mul_assoc] using
      deriv_mul_vanish (dir_ψ x v) hc.continuousAt (by simpa using ψ_out h)

/-- Summing compensates for the cost term's directional singularity. -/
def m (t : ℝ) := 8 + b t ^ 2 / 2

lemma cont_D_m (i : I) : Continuous (fun x => D x * m (x i)) := by
  simp_rw [m, mul_add, ← mul_div_assoc]
  exact (cont_D.mul continuous_const).add ((cont_D_sq i).div_const _)

lemma m_le {t : ℝ} (h : 0 < beta t) :
    -b' t ≤ m t ∧ -(b t ^ 2 + b' t) ≤ 16 - m t := by
  unfold m
  constructor <;> linarith [b_lower h]

/-- Axial compensation field. -/
def compensate (i : I) {k : ℝ} (hk : 0 < k) : Flux (I → ℝ) := by
  let bound (x : I → ℝ) := (16 - m (x i)) * k
  refine pack (Pi.single i 1) (fun x => b (x i) * -k) bound bound ?_ ?_
    (fun _ _ => le_rfl) ?_
  · simp_rw [← mul_assoc]
    exact (cont_ψ_b i).mul continuous_const
  · simp only [bound, ← mul_assoc, mul_sub]
    exact ((cont_D.mul continuous_const).sub (cont_D_m i)).mul continuous_const
  intro x h
  have hd : Dir D x (Pi.single i 1) (D x * b (x i)) := by
    simpa only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using dir_D x (Pi.single i 1)
  have hb := b_deriv (coord x (Pi.single i 1) i) (by simpa using h i)
  simp only [zero_smul, add_zero, Pi.single_eq_same, mul_one] at hb
  apply (Dini.of_deriv (hd.fun_mul (hb.mul_const (-k)))).mono
  simp only [zero_smul, add_zero, bound]
  have hl := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (m_le (h i)).2 hk.le)
    (D_nonneg x)
  linarith

def budget (x : I → ℝ) := ∑ i, m (x i)

lemma cont_D_budget : Continuous (fun x : I → ℝ => D x * budget x) := by
  simp_rw [budget, Finset.mul_sum]
  exact continuous_finsetSum _ fun i _ => cont_D_m i

namespace Row
variable (r : Row I)

def L (x : I → ℝ) := (∑ i, b (x i) * r.v i) + r.loc x

lemma cont_L : Continuous (fun x => ψ x * r.L x) := by
  simp_rw [L, mul_add, Finset.mul_sum, ← mul_assoc]
  exact (continuous_finsetSum _ fun i _ =>
    (cont_ψ_b i).mul continuous_const).add (cont_ψ.mul r.cl)

lemma L_deriv (x : I → ℝ) (h : core x) :
    ∃ a, -a ≤ budget x ∧ Dir r.L x r.v a := by
  obtain ⟨a, ha, hd⟩ := r.dl x h
  refine ⟨(∑ i, b' (x i) * r.v i * r.v i) + a, ?_, ?_⟩
  · have h' : -(∑ i, b' (x i) * r.v i * r.v i) ≤ budget x := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro i _
      apply le_trans _ (m_le (h i)).1
      have ht := mul_le_mul_of_nonpos_left (r.sq i) (b'_nonpos (x i))
      linarith
    linarith
  · refine (HasDerivAt.fun_sum (fun i _ => ?_)).fun_add hd
    simpa only [zero_smul, add_zero] using
      (b_deriv (coord x r.v i) (by simpa using h i)).mul_const (r.v i)

lemma mass_deriv (x : I → ℝ) (h : core x) :
    Dir (fun x => D x * r.w x) x r.v (D x * r.w x * r.L x) := by
  unfold Dir
  convert (dir_D x r.v).fun_mul (r.dw x h) using 1; try rfl
  simp only [zero_smul, add_zero, L]
  ring

def emit (k : ℝ) (x : I → ℝ) := r.w x * (r.f x + r.L x * (-k))

lemma push (x : I → ℝ) (h : core x) {k : ℝ} (hk : 0 < k) :
    Dini (fun t : ℝ => D (x + t • r.v) * r.emit k (x + t • r.v))
      (D x * (r.w x * ((r.f x) ^ 2 / (4 * k) - r.cost x + budget x * k))) := by
  obtain ⟨a, ha, hd⟩ := r.L_deriv x h
  have hf := r.df x h
  unfold emit
  simp_rw [← mul_assoc]
  apply ((hf.add (Dini.of_deriv (hd.mul_const (-k)))).mul_left _ (r.mass_deriv x h) _).mono
  · simp only [zero_smul, add_zero]
    have hi : r.L x * (r.f x + r.L x * (-k)) ≤ (r.f x) ^ 2 / (4 * k) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (r.f x - 2 * k * r.L x)]
    rw [mul_assoc (D x * r.w x), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (D_nonneg _) (r.wn _))
    linarith [mul_le_mul_of_nonneg_right ha hk.le]
  · exact (r.cf.continuousAt.comp (by fun_prop)).add (hd.continuousAt.mul continuousAt_const)
  · exact mul_nonneg (D_nonneg _) (r.wn _)

def field {k : ℝ} (hk : 0 < k) : Flux (I → ℝ) := by
  refine pack r.v (r.emit k)
    (fun x => r.w x * ((r.f x) ^ 2 / (4 * k) - r.cost x + budget x * k))
    (fun x => r.w x * ((r.f x) ^ 2 / (4 * k) + budget x * k)) ?_ ?_ ?_ (fun x h => r.push x h hk)
  · simp_rw [emit, mul_left_comm (ψ _) (r.w _), mul_add (ψ _), ← mul_assoc (ψ _)]
    exact r.cw.mul ((cont_ψ.mul r.cf).add (r.cont_L.mul continuous_const))
  · simp_rw [mul_left_comm (D _) (r.w _), mul_add (D _), ← mul_assoc (D _)]
    exact r.cw.mul ((cont_D.mul ((r.cf.pow 2).div_const _)).add
      (cont_D_budget.mul continuous_const))
  · intro x h
    exact mul_le_mul_of_nonneg_left (add_le_add (sub_le_self _ (r.cn x h)) le_rfl) (r.wn x)

end Row

/-- Simultaneous Fisher bound in one direction per record.
The mean - square discrepancy may vary arbitrarily; small cost depends on
dimension like the square root. -/
theorem select [Nonempty I] {R : Type*} [Fintype R]
    (r : R → Row I) {ε : ℝ} (he : 0 < ε)
    (mass : ∀ x, core x → (∑ j, (r j).w x) = 1)
    (energy : ∀ x, core x → ∑ j, (r j).w x * (r j).f x ^ 2 ≤ ε ^ 2) :
    ∃ x, core x ∧
      ∑ j, (r j).w x * (r j).cost x ≤ 18 * Real.sqrt (Fintype.card I) * ε := by
  let n := Fintype.card I
  let s := Real.sqrt (n : ℝ)
  have hn : 0 < (n : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : 0 < s := Real.sqrt_pos_of_pos hn
  have hs2 : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn.le
  let k := ε / s
  have hk : 0 < k := div_pos he hs
  let F : I ⊕ R → Flux (I → ℝ) := Sum.elim (fun i => compensate i hk) (fun j => (r j).field hk)
  by_contra! ha
  apply Flux.impossible F (fun x => D x * (s * ε))
    (cont_D.mul continuous_const) (support (fun x h => by simp [D_out h]))
    (fun x => mul_nonneg (D_nonneg x) (mul_nonneg hs.le he.le))
    (by simpa only [D_zero, one_mul] using mul_pos hs he)
  intro x
  rw [Fintype.sum_sum_type]

  change (∑ i, D x * ((16 - m (x i)) * k)) +
      (∑ j, D x * ((r j).w x *
        ((r j).f x ^ 2 / (4 * k) - (r j).cost x + budget x * k))) +
      D x * (s * ε) ≤ 0
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_add]
  by_cases h : core x
  case neg => simp [D_out h]
  apply mul_nonpos_of_nonneg_of_nonpos (D_nonneg _)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  simp_rw [mul_add, mul_sub, ← mul_div_assoc,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
  rw [mass x h]
  have hlow : 18 * s * ε ≤ ∑ j, (r j).w x * (r j).cost x := (ha x h).le
  have hu : (∑ j, (r j).w x * (r j).f x ^ 2) / (4 * k) ≤ s * ε := by
    rw [div_le_iff₀ (by positivity)]
    apply le_trans (energy x h)
    unfold k
    field_simp
    norm_num
  have eq : (Finset.univ.card (α := I) : ℝ) * k = s * ε := by
    change (n : ℝ) * (ε / s) = _
    rw [← hs2]
    field_simp
  unfold budget
  linarith

end Fisher
end
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
