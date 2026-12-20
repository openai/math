module
public import OAI.NumberTheory.BSD.C09.Spread.Defs
import OAI.NumberTheory.BSD.C09.Spread.Properties
import OAI.NumberTheory.BSD.C09.Spread.Test
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.C09.SpreadExit

open QHerm Sum Function Filter

variable {ι κ : Type}

def dup (D : QHerm (ι ⊕ κ)) (b : κ) (u v : ℝ) : QHerm ((ι ⊕ Unit) ⊕ κ) :=
  (D.submatrix (dupIndex b)).weight (dupWeight b u v)

/-- Raw test, with free correction and duplication weight on `b`. -/
def trial (D : QHerm (ι ⊕ κ)) (b : κ) (d t : ℝ) : QHerm ((ι ⊕ Unit) ⊕ κ) :=
  dup (D - spike (inr b) 1) b 1 t + spike (inr b) 1 + spike (inl (inr ())) d

def debit (r s : ℝ) : ℝ := (1-r) / p r s

/-! ### Shear -/

section Shear

variable (D : QHerm (ι ⊕ κ)) (b : κ)

private theorem weight_dup (u v U V : ℝ) :
    (dup D b u v).weight (dupWeight b U V) = dup D b (u * U) (v * V) := by
  classical
  unfold dup
  rw [weight_weight]
  congr 1
  ext ((i|i)|i) : 1 <;> simp [dupWeight]
  split <;> simp

variable [DecidableEq ι] [DecidableEq κ]

def sh (b : κ) (z : ℝ) : Matrix ((ι ⊕ Unit) ⊕ κ) ((ι ⊕ Unit) ⊕ κ) ℍ :=
  1 + Matrix.single (inl (inr ())) (inr b) (z : ℍ)

private theorem sh_eq (z : ℝ) :
    sh b z = Matrix.fromBlocks (1 : Matrix (ι ⊕ Unit) _ ℍ)
      (Matrix.single (inr ()) b z) 0 1 := by
  ext (i|i) (j|j) : 1 <;> simp [sh, Matrix.single_apply, Matrix.one_apply]

variable [Fintype ι] [Fintype κ]

private theorem shear_dup (u v z : ℝ) :
    (dup D b u v).cong (sh b z) = dup D b (u + z*v) v := by
  unfold dup
  rw [submatrix_eq_cong_one, weight_eq_cong, weight_eq_cong, cong_cong, cong_cong, cong_cong,
    Matrix.mul_assoc, sh, Matrix.add_mul, Matrix.one_mul]
  congr 1
  ext i j : 1
  rw [Matrix.add_apply]
  by_cases hi : i = inl (inr ())
  · subst i
    rw [Matrix.single_mul_apply_same]
    simp [dupWeight, dupIndex, add_mul, mul_assoc]
    exact Or.inl (Or.inl rfl)
  · have he : dupWeight b u v i = dupWeight b (u + z*v) v i := by
      rcases i with ((i|_)|i)
      · rfl
      · exact (hi rfl).elim
      · rfl
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hi]
    simp [he]

private theorem shear_noise (g z α d t : ℝ)
    (hh : g = t*t*α + 1) (lh : g*z = t*α) (ll : g*(z*z) = α+d) :
    (spike (inr b) g).cong (sh b z) =
      dup (ι := ι) (spike (inr b) α) b 1 t + spike (inr b) 1 +
        spike (inl (inr ())) d := by
  rw [spike_eq, diagonal_single, cong_smul, cong_rankOne]
  ext i j : 2
  rw [smul_m, Matrix.smul_apply, rankOne_apply, QCol.mul_e_apply, QCol.mul_e_apply]
  simp [sh, dup, dupIndex, dupWeight, spike_apply, Matrix.single_apply,
    Matrix.one_apply, Algebra.smul_def]
  rcases i with ((i|_)|i) <;> rcases j with ((j|_)|j) <;> simp

  · simpa using congrArg (fun x : ℝ => (x : ℍ)) ll
  · by_cases h : j = b <;> simp [h]
    simpa using congrArg (fun x : ℝ => (x : ℍ)) lh
  · by_cases h : i = b <;> simp [h]
    simpa using congrArg (fun x : ℝ => (x : ℍ)) lh
  · by_cases h : i = b <;> by_cases k : j = b <;> simp [h, k, hh]

end Shear

section Phase

variable (D : QHerm (ι ⊕ κ)) (b : κ)

private theorem trial_eq (r d t : ℝ) :
    trial D b d t =
      dup (D - spike (inr b) r) b 1 t +
      (dup (spike (inr b) (r-1)) b 1 t + spike (inr b) 1 + spike (inl (inr ())) d) := by
  classical
  rw [trial, ← add_assoc, ← add_assoc]
  congr 2
  ext : 2
  simp [dup, spike_apply]
  split <;> simp [← smul_add]

private theorem wt_add (B C : QHerm ι) (w : ι → ℝ) :
    (B + C).weight w = B.weight w + C.weight w := by
  ext : 2; simp [smul_add]

variable [Fintype ι] [Fintype κ]

theorem phase_test [DecidableEq ι] [DecidableEq κ]
    {r s : ℝ} (hr : 0 < r) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ((D.exitTest b r (phase r s)).weight
        (dupWeight b (Real.sqrt r / p r s) (Real.sqrt (p r s)))).cong
        (sh b (Real.sqrt s * (r-1) / p r s)) =
      trial D b (debit r s) (Real.sqrt s) := by
  have hp := p_pos hr hs
  rw [exitTest, ← dup, wt_add, weight_dup, weight_spike, cong_add, shear_dup,
    dupWeight_eq, Sum.elim_inr, ite_eq_left rfl, mul_one, Real.sq_sqrt hp.le, trial_eq _ _ r]

  have ht : Real.sqrt (phase r s) / Real.sqrt r * Real.sqrt (p r s) = Real.sqrt s := by
    rw [phase, Real.sqrt_div (mul_nonneg hs.1 hr.le), Real.sqrt_mul hs.1]
    field_simp
  rw [ht]
  congr 1
  · congr 1
    field_simp
    cash only [hs.1] unfold [p]
  · apply shear_noise
    · cash only [hs.1] unfold [p]
    · cash only [hp]
    · unfold debit
      field_simp
      cash only [hs.1] unfold [p]

private theorem vol_dupWeight (N : Numerics) [N.CenterBasic] (P : WGraph ι)
    (E : QHerm ((ι ⊕ Unit) ⊕ κ)) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    N.mixedV (P.join 0) (E.weight (dupWeight b u v)) =
      u^2 * (v^2)^N.a * N.mixedV (P.join 0) E := by
  classical
  rw [dupWeight_eq, N.mixedV_weight]
  · simp [Fintype.prod_sum_type, apply_ite (· ^ 2)]
  · rintro (i|i)
    · simp
    · exact hu
  · intro i
    split
    · exact hv.ne'
    · exact one_ne_zero
  · rintro (i|i) j hi
    · exact (hi rfl).elim
    · cases j <;> rfl

def factor (a : ℕ) (r s t : ℝ) : ℝ :=
  (r / p r t)^a * (p r s * p r t / r)

theorem phase_volume (N : Numerics) [N.CenterBasic] (P : WGraph ι)
    {r s : ℝ} (hr : 0 < r) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    N.mixedV (P.join 0) (trial D b (debit r s) (Real.sqrt s)) * factor N.a r s s =
      N.exitBound P D b r (phase r s) := by
  classical
  have hp := p_pos hr hs
  rw [← phase_test _ _ hr hs, sh_eq, N.mixedV_shear, vol_dupWeight _ _ _ _ (by positivity)
    (by positivity), factor, Numerics.exitBound,
    div_pow, Real.sq_sqrt hr.le, Real.sq_sqrt hp.le, div_pow]
  field_simp

end Phase

section Trial

/-- Effective matrix from a partial spread. -/
theorem trial_transfer [DecidableEq κ] (D : QHerm (ι ⊕ κ)) (b : κ) (d t : ℝ) :
    (trial D b d 1).transfer id (fun i => if i = b then t else 1) 1 =
      trial D b d t := by
  classical
  unfold trial transfer
  have hw : Sum.elim (1 : ι ⊕ Unit → ℝ) (fun i => if i = b then t else 1) =
      dupWeight b 1 t := by
    ext ((i|i)|i) : 1 <;> simp [dupWeight]
  rw [hw, Sum.map_id_id, submatrix_id, add_assoc, add_sub_assoc, wt_add, weight_dup,
    one_mul, one_mul, add_assoc, add_assoc]

  congr 1
  ext (i|i) (j|j) : 2 <;> simp [← hw, spike_apply, spreadDiag_inr]
  by_cases e : i = j
  · by_cases h : j = b <;> simp [e, h]
  · simp [e, show ¬(i = b ∧ j = b) from fun ⟨h,g⟩ => e (h.trans g.symm)]

/-- A raw trial with both duplicated weights one. -/
theorem trial_full (D : QHerm (ι ⊕ κ)) (b : κ) (d : ℝ) :
    trial D b d 1 - spreadDiag 1 =
      (D - spreadDiag 1).submatrix (dupIndex b) + spike (inl (inr ())) d := by
  classical
  rw [trial, add_sub_right_comm]
  congr 1
  ext ((i|_)|i) ((j|_)|j) : 2 <;>
    simp [dup, dupWeight, dupIndex, spreadDiag_inr, spike_apply, eq_comm]

end Trial

section Limits

variable {α : Type} {l : Filter α}
variable {r s t d : α → ℝ} {r₀ s₀ t₀ d₀ : ℝ}

theorem tendsto_p (hr : Tendsto r l (𝓝 r₀)) (hs : Tendsto s l (𝓝 s₀)) :
    Tendsto (fun i => p (r i) (s i)) l (𝓝 (p r₀ s₀)) :=
  (hs.mul (hr.sub_const _)).const_add _

theorem tendsto_debit (hr : Tendsto r l (𝓝 r₀)) (hs : Tendsto s l (𝓝 s₀))
    (hp : p r₀ s₀ ≠ 0) :
    Tendsto (fun i => debit (r i) (s i)) l (𝓝 (debit r₀ s₀)) :=
  (hr.const_sub _).div (tendsto_p hr hs) hp

theorem tendsto_factor (a : ℕ)
    (hr : Tendsto r l (𝓝 r₀)) (hs : Tendsto s l (𝓝 s₀)) (ht : Tendsto t l (𝓝 t₀))
    (hr₀ : r₀ ≠ 0) (hp : p r₀ t₀ ≠ 0) :
    Tendsto (fun i => factor a (r i) (s i) (t i)) l (𝓝 (factor a r₀ s₀ t₀)) :=
  ((hr.div (tendsto_p hr ht) hp).pow _).mul
    (((tendsto_p hr hs).mul (tendsto_p hr ht)).div hr hr₀)

variable [Fintype ι] [Fintype κ]

theorem tendsto_trial (b : κ) {D : α → QHerm (ι ⊕ κ)} {D₀}
    (hD : Tendsto D l (𝓝 D₀)) (hd : Tendsto d l (𝓝 d₀)) (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun i => trial (D i) b (d i) (t i)) l (𝓝 (trial D₀ b d₀ t₀)) := by
  unfold trial dup
  refine (Tendsto.add_const _ ?_).add (((continuous_spike _).tendsto _).comp hd)
  exact (continuous_weight.tendsto _).comp
    ((((continuous_submatrix _).tendsto _).comp (hD.sub_const _)).prodMk_nhds
      (tendsto_dupWeight b tendsto_const_nhds ht))

end Limits

/-! ### A single step

Single out `Upto.last`, yielding an ordinary transfer of a raw trial
to the remaining expanded indices. The transfer is partial at `b`
and full elsewhere.
-/

section Prior

variable [DecidableEq κ]
variable (b : κ) {n : ℕ} (k : Fin n)

def count (i : κ) := if i = b then k.val else n

theorem count_le (i : κ) : count b k i ≤ n := by
  unfold count
  split
  · exact k.isLt.le
  · exact le_rfl

abbrev Prior := Σ i : κ, Fin (count b k i)

def push (x : Prior b k) : Upto b k :=
  ⟨(x.1, Fin.castLE (count_le b k x.1) x.2), by
    intro h
    have e : count b k x.1 = k.val := ite_eq_left h
    exact Fin.le_def.mpr ((le_of_lt x.2.isLt).trans_eq e)⟩

theorem push_injective : Injective (push b k) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  have hx : x = y := congrArg (fun z : Upto b k => z.val.1) h
  subst y
  have hi : i = j := Fin.ext (congrArg (fun z : Upto b k => z.val.2.val) h)
  subst j; rfl

theorem push_ne (x : Prior b k) : push b k x ≠ Upto.last b k := by
  intro h
  have e : count b k x.1 = k.val := ite_eq_left (congrArg (fun z : Upto b k => z.val.1) h)
  exact (x.2.isLt.trans_eq e).ne (congrArg (fun z : Upto b k => z.val.2.val) h)

def splitLast : (ι ⊕ Unit) ⊕ Prior b k → ι ⊕ Upto b k :=
  Sum.elim (Sum.elim inl (fun _ => inr (Upto.last b k))) (inr ∘ push b k)

theorem splitLast_bijective : Bijective (splitLast (ι := ι) b k) := by
  constructor
  · refine Sum.elim_injective.mpr ⟨Sum.elim_injective.mpr
      ⟨inl_injective, injective_of_subsingleton _, fun i j => by simp⟩,
      inr_injective.comp (push_injective b k), ?_⟩
    rintro (i|i) x
    · simp
    · simpa using (push_ne b k x).symm
  · rintro (i|⟨⟨i,j⟩,h⟩)
    · exact ⟨inl (inl i), rfl⟩
    by_cases hj : j.val < count b k i
    · exact ⟨inr ⟨i,⟨j.val,hj⟩⟩, rfl⟩
    · by_cases hi : i = b
      · have he : j = k := (h hi).antisymm (Fin.le_def.mpr (by simpa [count, hi] using hj))
        subst i; subst j
        exact ⟨inl (inr ()), rfl⟩
      · simp [count, hi] at hj

end Prior

section Step

variable [DecidableEq κ]
variable (D : QHerm (ι ⊕ κ)) (a : ℕ) (b : κ) (r : ℝ) {n : ℕ} (k : Fin n)

def rescale : (ι ⊕ Unit) ⊕ Prior b k → ℝ :=
  Sum.elim (Sum.elim 1 (fun _ => Real.sqrt n)) 1

def last : (ι ⊕ Unit) ⊕ Prior b k := inl (inr ())

def credit (a : ℕ) (r : ℝ) (k : Fin n) : ℝ :=
  n * ((a : ℝ)⁻¹ - exitLength a r k / a)

def step (d : ℝ) : QHerm ((ι ⊕ Unit) ⊕ Prior b k) :=
  (trial D b d 1).transfer Sigma.fst (fun _ => 1 / Real.sqrt n) (fun _ => (a : ℝ)⁻¹)

def scaled : QHerm ((ι ⊕ Unit) ⊕ Prior b k) :=
  ((D.shorten a b r k).submatrix (splitLast b k)).weight (rescale b k)

/-- After rescaling the selected row, an exact transfer except for a spike. -/
theorem step_eq (d : ℝ) :
    step D a b k d = scaled D a b r k + spike (last b k) (d - credit a r k) := by
  classical
  rw [step, transfer, trial_full, submatrix_add, submatrix_submatrix, wt_add, scaled,
    shorten, expand, transfer, submatrix_sub _ _ (splitLast b k), submatrix_submatrix,
    submatrix_add,
    submatrix_weight, submatrix_submatrix, add_sub_assoc, wt_add,
    weight_weight, add_assoc, add_assoc]

  congr 1
  · congr 1
    · congr 1
      ext ((i|_)|i) : 1 <;> rfl
    · ext ((i|_)|i) : 1 <;> simp [rescale, splitLast, (Real.sqrt_pos.mpr (count_pos k)).ne']
  have hz : splitLast (ι := ι) b k (last b k) = inr (Upto.last b k) := rfl
  rw [← hz, submatrix_spike _ _ (splitLast_bijective b k).injective]
  ext i j : 2
  simp [spike_apply]
  rcases i with ((i|_)|i) <;> rcases j with ((j|_)|j) <;>
    simp [splitLast, rescale, last, spreadDiag_inr, Subtype.val_inj, (push_injective b k).eq_iff,
      push_ne, Ne.symm (push_ne _ _ _)]

  have hcast (m : ℕ) : (((m : ℝ)) : ℍ) = m := map_natCast (algebraMap ℝ ℍ) m
  simp [credit, Algebra.smul_def, hcast]

theorem credit_le (ha : 0 < (a : ℝ)) (hr : 0 < r) :
    credit a r k ≤ debit r (frac k.castSucc) := by
  have hn := (count_pos k)
  have hp := p_pos hr (frac_mem k.castSucc)
  unfold credit debit
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (div_le_div_of_nonneg_right (exitLength_lower a hr k) ha.le) _) hn.le) ?_
  apply le_of_eq
  field_simp
  ring

variable [Fintype ι] [Fintype κ]
variable (N : Numerics) [N.CenterBasic] (P : WGraph ι)

theorem V_scaled :
    N.V ((P.join 0).join 0) (scaled D N.a b r k) =
      n * N.V (P.join 0) (D.shorten N.a b r k) := by
  rw [scaled, N.V_weight]
  · let e := Equiv.ofBijective _ (splitLast_bijective (ι := ι) b k)
    have he : (P.join 0).join 0 = (P.join 0).sub e :=
      Edges.ext (by rintro ((i|_)|i) ((j|_)|j) <;> rfl)
    rw [he, show splitLast b k = ⇑e by rfl, N.V_reindex]
    simp [rescale, Fintype.prod_sum_type]
  · rintro ((i|_)|i)
    · exact zero_lt_one
    · exact Real.sqrt_pos.mpr (count_pos k)
    · exact zero_lt_one
  · rintro ((i|_)|i) j hi
    · exact (hi rfl).elim
    · rcases j with ((j|_)|j) <;> rfl
    · exact (hi rfl).elim

theorem V_step (hr : 0 < r) :
    n * N.V (P.join 0) (D.shorten N.a b r k) ≤
      N.V ((P.join 0).join 0) (step D N.a b k (debit r (frac k.castSucc))) := by
  classical
  rw [← V_scaled, step_eq D _ b r, spike_eq]
  apply N.V_add_diagonal
  exact Pi.single_nonneg.mpr (sub_nonneg.mpr (credit_le _ _ _ N.a_pos hr))

/-- Normalized step bound, to average against probability on the steps. -/
def score (N : Numerics) (P : WGraph ι) (D : QHerm (ι ⊕ κ)) (b : κ) (r : ℝ) (k : Fin n) : ℝ :=
  N.V ((P.join 0).join 0) (step D N.a b k (debit r (frac k.castSucc))) *
    factor N.a r (frac k.castSucc) (frac k.succ)

theorem le_score (hr : 0 < r) :
    N.V (P.join 0) (D.shorten N.a b r k) * ∏ j ∈ Finset.Ioi k, exitLength N.a r j ≤
      score N P D b r k * prob r k := by
  have hn := count_pos k
  have hp := prob_pos hr k
  rw [score, factor, ← normalized _ hr, ← mul_div_assoc, div_mul_eq_mul_div,
    mul_comm (prob r k), mul_div_mul_right _ _ hp.ne', le_div_iff₀ hn, mul_right_comm,
    mul_comm _ (n:ℝ)]
  exact mul_le_mul_of_nonneg_right (V_step _ _ _ _ _ _ hr)
    (Finset.prod_nonneg fun _ _ => (exitLength_pos _ hr _).le)

theorem exitError_le (hn : 0 < n) (hr : 0 < r) {x : ℝ}
    (h : ∀ k : Fin n, score N P D b r k ≤ x) :
    N.exitError P D b r n ≤ x := by
  calc
    _ ≤ ∑ k : Fin n, x * prob r k :=
      Finset.sum_le_sum fun k _ => (le_score _ _ _ _ _ _ hr).trans
        (mul_le_mul_of_nonneg_right (h k) (prob_pos hr k).le)
    _ = _ := by rw [← Finset.mul_sum, sum_prob hn hr, mul_one]

end Step

end OAI.NumberTheory.BSD.C09.SpreadExit
