module

public import OAI.NumberTheory.ABC.Rational.ProbesRecord

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Rational

open ABC.Rational Probes MvPolynomial Real

/-- The integer assignment gives an exact sum with three nonzero entries. -/
@[expose] public def IsLabel {σ : Type} {E : ℕ} (F : Form σ E) (y : σ → ℤ) : Prop :=
  (eval y (F.a 0) + eval y (F.a 1) = eval y (F.a 2)) ∧
    ∀ i, eval y (F.a i) ≠ 0

variable {M : ℕ} {P : Param}

/-! ### Restoring the relation by small multipliers -/

private lemma lift_pos [NeZero M] (x : ZMod M) :
    ∃ a : ℤ, 0 < a ∧ ‖a‖ ≤ M ∧ (a : ZMod M) = x := by
  refine ⟨(↑((x - 1).val + 1) : ℤ), by positivity, ?_, ?_⟩
  · rw [Int.norm_natCast]
    exact Nat.cast_le.mpr (ZMod.val_lt (x - 1))
  · rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val,
      sub_add_cancel]

private lemma lift_sum [NeZero M] {A : Fin 3 → ℤ} {B : ℝ}
    (hsize : ∀ i, ‖A i‖ ≤ B)
    (hsum : (A 0 : ZMod M) + A 1 = A 2)
    (hcop : IsCoprime (A 0 : ZMod M) (A 1)) :
    ∃ u : Fin 3 → ℤ,
      u 0 * A 0 + u 1 * A 1 = u 2 * A 2 ∧
      (∀ i, (u i : ZMod M) = 1) ∧
      ∀ i, ‖u i‖ ≤ 5 * (M : ℝ) * B := by
  obtain ⟨a', b', hab⟩ := hcop
  obtain ⟨a, -, ha, ha'⟩ := lift_pos a'
  obtain ⟨b, -, hb, hb'⟩ := lift_pos b'
  let v : Fin 3 → ℤ := ![a, b, 0]
  have hv (i) : ‖v i‖ ≤ M := by
    fin_cases i
    · exact ha
    · exact hb
    · exact (norm_zero (E := ℤ)).trans_le (by positivity)
  refine ⟨fun i => (a * A 0 + b * A 1) - v i * (A 0 + A 1 - A 2), ?_, ?_, ?_⟩
  · simp only [show v 0 = a from rfl, show v 1 = b from rfl, show v 2 = 0 from rfl]
    ring
  · intro i
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, hsum, sub_self, mul_zero,
      sub_zero, ha', hb', hab]
  · intro i
    refine (norm_sub_le_of_le
      (norm_add_le_of_le (norm_mul_le_of_le ha (hsize _)) (norm_mul_le_of_le hb (hsize _)))
      (norm_mul_le_of_le (hv i) (norm_sub_le_of_le
        (norm_add_le_of_le (hsize _) (hsize _)) (hsize _)))).trans ?_
    exact le_of_eq (by ring)

/-! ### Scaling one block of digits -/

private def coeffScale (u : Fin 3 → ℤ) : P.Axis → ℤ
  | none => 1
  | some (i, x, _) => if x.val = 0 then u i else 1

private lemma coeffScale_cases (u : Fin 3 → ℤ) (j : P.Axis) :
    coeffScale u j = 1 ∨ ∃ i, coeffScale u j = u i := by
  rcases j with _ | ⟨i, x, j⟩
  · exact .inl rfl
  rw [coeffScale]
  split
  · exact .inr ⟨i, rfl⟩
  · exact .inl rfl

section
variable (c : P.Code)

private lemma eval_g (y : P.Axis → ℤ) (i : Fin 3) (x : Fin P.E) :
    eval y ((digitForm c).g i x) =
      ∑ j, y (coord c i x j) * y none ^ j.val := by
  change eval y (Digits.poly none (coord c i x)) = _
  simp only [Digits.poly, map_sum, map_mul, map_pow, eval_X]

private lemma scale_entry (y : P.Axis → ℤ) (u : Fin 3 → ℤ) (i : Fin 3) :
    eval (fun j => coeffScale u j * y j) ((digitForm c).a i) =
      u i * eval y ((digitForm c).a i) := by
  have aux (x : Fin P.E) :
      eval (fun j => coeffScale u j * y j) ((digitForm c).g i x) =
        (if x.val = 0 then u i else 1) * eval y ((digitForm c).g i x) := by
    simp only [eval_g, coord, coeffScale, one_mul, Finset.mul_sum, mul_assoc]
  simp only [Form.a, map_prod, map_pow, aux, mul_pow, Finset.prod_mul_distrib]
  refine congrArg (· * _) ?_
  let x₀ : Fin P.E := ⟨0, E_pos P⟩
  rw [Finset.prod_eq_single_of_mem x₀ (Finset.mem_univ _)]
  · rw [ite_eq_left (show x₀.val = 0 from rfl), show powIdx x₀ = 1 from rfl, pow_one]
  · intro x _ h
    rw [ite_eq_right (show x.val ≠ 0 from fun hx => h (Fin.ext hx)), one_pow]

/-! ### Entry estimates -/

private lemma entry_positive {y : P.Axis → ℤ} (hy : ∀ j, 0 < y j) (i : Fin 3) :
    0 < eval y ((digitForm c).a i) := by
  simp only [Form.a, map_prod, map_pow, eval_g]
  refine Finset.prod_pos ?_
  intro x _
  exact pow_pos (Finset.sum_pos (fun _ _ => mul_pos (hy _) (pow_pos (hy _) _))
    ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩) _

open scoped Transcendence.MvPolynomialNorm in
private lemma entry_bound {y : P.Axis → ℤ} {L : ℝ}
    (hL : 1 ≤ L) (hy : ∀ j, ‖y j‖ ≤ exp (L - 1)) (i : Fin 3) :
    ‖eval y ((digitForm c).a i)‖ ≤ exp ((P.k : ℝ) ^ 2 * L) := by
  have he : 1 ≤ exp (L - 1) := one_le_exp (sub_nonneg.mpr hL)
  have hg (x : Fin P.E) :
      ‖eval y ((digitForm c).g i x)‖ ≤ exp ((digitForm c).n i x * L) := by
    have :=
      mul_le_mul (norm_g c i x) (pow_le_pow_right₀ he ((digitForm c).deg i x))
        (by positivity) (by positivity)
    refine (norm_eval_le_pow he hy _).trans (this.trans ?_)
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    exact le_of_eq (by ring)
  have hk : (digitForm c).k i ≤ (P.k : ℝ) ^ 2 := by
    exact_mod_cast ((digitForm c).k_le i).trans ((Nat.le_add_right _ 3).trans (K_rough c))
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk (zero_le_one.trans hL)))
  simp only [Form.a, map_prod, map_pow, Form.k, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul,
    mul_assoc, exp_sum]
  refine (Finset.norm_prod_le ..).trans (Finset.prod_le_prod₀ (by intros; positivity) ?_)
  intro x _
  rw [exp_nat_mul]
  exact (norm_pow_le ..).trans (pow_le_pow_left₀ (by positivity) (hg x) _)

end

/-! ### Building the replacement -/

private lemma eval_mod {σ : Type} {y z : σ → ℤ} (P : MvPolynomial σ ℤ)
    (h : ∀ j, (y j : ZMod M) = z j) :
    (eval y P : ZMod M) = eval z P := by
  let φ := Int.castRingHom (ZMod M)
  change φ _ = φ _
  rw [eval₂_comp, eval₂_comp, show φ ∘ y = φ ∘ z from funext h]

private lemma size_slack {k L : ℝ} (hk : 10 ≤ k) (hL : 1 ≤ L)
    (hM : M ≤ exp (L - 1)) :
    (5 * (M : ℝ) * exp (k ^ 2 * L)) * M ≤ exp (k ^ 3 * L) := by
  have hm : M ≤ exp L := hM.trans (exp_le_exp.mpr (by linarith))
  have h5 : 5 ≤ exp (4 * L) := by linarith only [add_one_le_exp (4 * L), hL]
  calc
    _ ≤ exp (4 * L) * exp L * exp (k ^ 2 * L) * exp L := by gcongr
    _ = exp ((k ^ 2 + 6) * L) := by
      rw [← exp_add, ← exp_add, ← exp_add]
      congr 1
      ring
    _ ≤ _ := by
      have : 1 ≤ k ^ 2 := one_le_pow₀ (by linarith only [hk])
      rw [pow_succ k 2]
      apply exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hL)
      linarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg k), this]

variable {t : Triple}

/-- The original record gives a label. -/
public lemma target_label (r : Record P t) : IsLabel (digitForm r.c) r.z := by
  constructor
  · rw [r.eval_entry, r.eval_entry, r.eval_entry, ← Nat.cast_add]
    exact congrArg Nat.cast t.add
  · intro i
    rw [r.eval_entry]
    exact_mod_cast (entry_pos t i).ne'

/-- A replacement label modulo M, with size controlled by M. -/
public lemma replace_label (r : Record P t) (hM : 1 < M) {L : ℝ}
    (hL : 1 ≤ L) (hsize : M ≤ exp (L - 1)) :
    ∃ y, IsLabel (digitForm r.c) y ∧
      (∀ j, (y j : ZMod M) = r.z j) ∧
      ∀ j, |(y j : ℝ)| ≤ exp ((P.k : ℝ) ^ 3 * L) := by
  let : Fact (1 < M) := ⟨hM⟩
  choose y ypos ysize ymod using fun j => lift_pos (r.z j : ZMod M)
  let A i := eval y ((digitForm r.c).a i)
  let B := exp ((P.k : ℝ) ^ 2 * L)
  have Asize (i) : ‖A i‖ ≤ B :=
    entry_bound r.c hL (fun j => (ysize j).trans hsize) i
  have Amod (i) : (A i : ZMod M) = t.val i := by
    unfold A
    rw [eval_mod _ ymod, r.eval_entry, Int.cast_natCast]
  have Asum : (A 0 : ZMod M) + A 1 = A 2 := by
    rw [Amod, Amod, Amod, ← Nat.cast_add]
    exact congrArg Nat.cast t.add
  have Acop : IsCoprime (A 0 : ZMod M) (A 1) := by
    rw [Amod, Amod]
    exact t.cop.cast
  obtain ⟨u, usum, umod, usize⟩ := lift_sum Asize Asum Acop
  refine ⟨fun j => coeffScale u j * y j, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [scale_entry, scale_entry, scale_entry]
    exact usum
  · intro i
    rw [scale_entry]
    have hu : u i ≠ 0 := by
      intro h
      exact one_ne_zero ((umod i).symm.trans (by rw [h, Int.cast_zero]))
    exact mul_ne_zero hu (entry_positive _ ypos i).ne'
  · intro j
    rcases coeffScale_cases u j with h | ⟨i, h⟩
    · simp only [h, one_mul, ymod]
    · simp only [h, Int.cast_mul, umod, one_mul, ymod]
  · intro j
    rw [← Int.norm_eq_abs]
    apply le_trans _ (size_slack (ten_le_k P) hL hsize)
    refine norm_mul_le_of_le ?_ (ysize j)
    rcases coeffScale_cases u j with h | ⟨i, h⟩
    · have : 0 ≤ L := zero_le_one.trans hL
      rw [h, norm_one]
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (Nat.one_le_cast.mpr hM.le))
        (one_le_exp (by positivity))
    · exact h ▸ usize i

/-- Probe entries respect any modulus (being evaluations of integral polynomials). -/
public lemma probe_mod {σ : Type} {E : ℕ} {y z : σ → ℤ} (F : Form σ E)
    (h : ∀ j, (y j : ZMod M) = z j)
    (ε : ℝ) (T J : ℕ) (i : Fin 3) (r c) :
    (F.S ε T J y i r c : ZMod M) = F.S ε T J z i r c := by
  rw [Form.S_apply, Form.S_apply, coeff_translate, coeff_translate]
  split
  · exact eval_mod _ h
  · rfl

end OAI.NumberTheory.ABC.Effective.Rational
