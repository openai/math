module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Chamber.Algebra
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Main
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Incidence

/-!
# Choosing directions for the chamber trials
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment.Chamber
open Matrix Filter Energy C11EC
variable (c : Chamber)

def dpos (i : Bool) : BVec := c.pair 1001 (if i then 1000 else -1000)
def dneg (i : Bool) : BVec := c.pair 999 (if i then 1000 else -1000)

lemma coprime_pos (i) : IsCoprime (c.dpos i 0) (c.dpos i 1) := by
  have h : IsCoprime (1001 : ℤ) 1000 := ⟨1, -1, by norm_num⟩
  cases i <;> cases e : c.pos <;> simp [dpos, pair, e, h, h.symm, h.neg_right, h.neg_right.symm]

lemma coprime_neg (i) : IsCoprime (c.dneg i 0) (c.dneg i 1) := by
  have h : IsCoprime (999 : ℤ) 1000 := ⟨-1, 1, by norm_num⟩
  cases i <;> cases e : c.pos <;> simp [dneg, pair, e, h, h.symm, h.neg_right, h.neg_right.symm]

def transverse (w : BVec) : Fin 2 → ℝ := fun j => perp w j

def half (β : Beta) (w : BVec) : β.Form (Fin 2) :=
  (1/2 : ℝ) • β.sq (transverse w)

lemma half_nonneg (β : Beta) (w : BVec) : 0 ≤ half β w :=
  smul_nonneg (by norm_num) (β.sq_nonneg _)


lemma pos_sum (β : Beta) : ∑ i, half β (c.dpos i) = c.B β := by
  rw [Fintype.sum_bool]
  apply Form.ext_quad
  intro x
  simp only [Form.quad, B, half, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Form.bilin_eq, Beta.sq_apply, SymMat.ev_sq, smul_eq_mul]
  cases h : c.pos <;>
    simp [dotProduct, Fin.sum_univ_two, dpos, transverse, p, q, pair, h] <;> ring

lemma neg_sum (β : Beta) : ∑ i, half β (c.dneg i) = c.A β := by
  rw [Fintype.sum_bool]
  apply Form.ext_quad
  intro x
  simp only [Form.quad, A, half, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Form.bilin_eq, Beta.sq_apply, SymMat.ev_sq, smul_eq_mul]
  cases h : c.pos <;>
    simp [dotProduct, Fin.sum_univ_two, dneg, transverse, p, q, pair, h] <;> ring

lemma d_qval_pos (i) : qval c.d (c.dpos i) = 2001 * c.n := by
  cases i <;> cases h : c.pos <;>
    rw [qval_fin_two c.d_symm] <;> simp [dpos, d, pair, h] <;> ring

lemma d_qval_neg (i) : qval c.d (c.dneg i) = -(1999 * c.n) := by
  cases i <;> cases h : c.pos <;>
    rw [qval_fin_two c.d_symm] <;> simp [dneg, d, pair, h] <;> ring

lemma count : (Nat.card (middle c.d) : ℝ) = (c.n : ℝ)^2 := by
  have h : -c.d.det = (c.n : ℤ)^2 := by
    cases e : c.pos <;> simp [d, pair, e, sq]
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, h, ← Nat.cast_pow]
  rw [← Nat.cast_pow, Int.toNat_natCast]

private lemma signs (pos : Bool) (T : TBin) :
    ∀ᶠ n in atTop, let c := mk pos n
      (c.d + T).det < 0 ∧
      (∀ i, 0 < qval (c.d + T) (c.dpos i)) ∧
      (∀ i, qval (c.d + T) (c.dneg i) < 0) := by
  have h (b : ℤ) : ∀ᶠ n : ℕ in atTop, b < n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop b)
  simp only [add_qval, d_qval_pos, d_qval_neg, eventually_and, eventually_all]
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · filter_upwards [(R_tendsto pos T).eventually (eventually_gt_atTop 0)] with n hn
    rw [R, neg_pos] at hn; exact_mod_cast hn
  · filter_upwards [h (-qval T ((mk pos 0).dpos i))] with n hn
    unfold dpos pair at *; dsimp at *; omega
  · filter_upwards [h (qval T ((mk pos 0).dneg i))] with n hn
    unfold dneg pair at *; dsimp at *; omega

variable {S : Finset TBin} {I : Type}

lemma perp_row (ε : I → ℤ) (w : BVec) (i : I) :
    ∑ j, ((rowProj ε *ᵥ w) (i, j) : ℝ) * transverse w j = 0 := by
  simp [Fin.sum_univ_two, rowProj_mulVec, transverse]
  ring

lemma rows {ε : I → ℤ} (he : ∀ i, ε i ^ 2 = 1) {w : BVec}
    (h : IsCoprime (w 0) (w 1)) : PathRows (rowProj ε *ᵥ w) := by
  intro i
  left
  obtain ⟨a,b,h⟩ := h
  simp only [rowProj_mulVec]
  exact ⟨a * ε i, b * ε i, by linear_combination ε i ^ 2 * h + he i⟩

variable [Fintype I]

def shift (t : I → S) : TBin := c.d + ∑ i, (t i).val

variable [DecidableEq I]

lemma shift_eq {ε : I → ℤ} (he : ∀ i, ε i ^ 2 = 1) (t : I → S) :
    c.shift t = c.d + (rowProj ε)ᵀ * wordBin t * rowProj ε := by
  rw [shift]
  congr 1
  ext i j
  simp [Matrix.mul_apply, rowProj_apply, wordBin, Fintype.sum_prod_type, mul_ite,
    ite_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  linear_combination -(t x).val i j * he x

variable [DecidableEq Γ]

structure System (S : Finset TBin) (ε : I → ℤ) where
  inc : Incidence (rowProj ε) c.dpos c.dneg
  stage : Realization inc c.d 0
  lim (t : I → S) : Realization inc (c.shift t) (wordBin t)
  neg (t : I → S) : (c.shift t).det < 0

lemma system [IncidenceFacts] (hs : ∀ t : I → S, (wordBin t).IsSymm)
    {ε : I → ℤ} (he : ∀ i, ε i ^ 2 = 1) (pos : Bool) :
    ∀ᶠ n in atTop, Nonempty ((mk pos n).System S ε) := by
  let U := insert 0 (Set.range (fun t : I → S => wordBin t))
  have hu : U.Finite := (Set.finite_range _).insert _
  filter_upwards [(eventually_all_finite hu).mpr
    (fun T _ => signs pos ((rowProj ε)ᵀ * T * rowProj ε))] with n hn
  let c := mk pos n
  obtain ⟨inc,h⟩ := IncidenceFacts.exists_incidence (rowProj ε) _ _
    c.coprime_pos c.coprime_neg c.d c.d_symm U hu (.inl rfl)
    (fun T hT => ⟨by rcases hT with rfl | ⟨t,rfl⟩; rfl; exact hs t, hn T hT⟩)
  refine ⟨inc, ?_, fun t => ?_, fun t => ?_⟩
  · apply Classical.choice
    simpa using h 0 (.inl rfl)
  · rw [shift_eq _ he]
    exact (h _ (.inr ⟨t,rfl⟩)).some
  · rw [shift_eq _ he]
    exact (hn _ (.inr ⟨t,rfl⟩)).1

end OAI.NumberTheory.BSD.RADCOM.C11.Moment.Chamber
