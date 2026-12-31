module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale

/-!
# Basic calculus for `G.Dom`

Modulo eventual equality, `G.Dom` on real sequences is a total preorder
by size, multiplicative and ultrametric for addition. For general norms
most of this follows immediately by taking norms and using ultrafilter
trichotomy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

/-- Induction for the pointwise sum of sequences. -/
theorem seq_sum_induction {A : ℋ (Type*)} [∀ [Cur], AddCommMonoid A] {ι : Type*}
    {s : Finset ι} {f : ℋ (ι → A)} (P : (ℋ A) → Prop)
    (add : ∀ {x y : ℋ A}, P x → P y → P (x + y)) (zero : P 0)
    (h : ∀ i ∈ s, P (f i)) : P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..)) (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem Scale.large_rpow (K : Scale) {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    Ev (c ≤ K.val ^ ε) := by
  evt [K.large ((max c 0) ^ (ε⁻¹))] with h
  exact (le_max_left ..).trans
    ((Real.rpow_inv_le_iff_of_pos (le_max_right ..) K.pos.le hε).mp h)

namespace Gauge.Dom

variable {G : Gauge} {a b c d : ℋ ℝ} {E F : ℋ (Type*)}

section
variable [∀ [Cur], Norm E] [∀ [Cur], Norm F] {x : ℋ E} {y : ℋ F}

theorem of_ordinary (h : ordinary.Dom x a) : G.Dom x a := by
  cases G with
  | ordinary => exact h
  | byScale K =>
    obtain ⟨c, h⟩ := h
    intro ε hε
    evt [h, K.large_rpow hε c] with h hc
    exact h.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))

theorem of_const {C : ℝ} (h : Ev (‖x‖ ≤ C * |a|)) : G.Dom x a :=
  of_ordinary ⟨C, h⟩

theorem of_le (h : Ev (‖x‖ ≤ |a|)) : G.Dom x a :=
  of_const (C := 1) (h.mono fun h => by rw [one_mul]; exact h)

theorem mono_left (hy : G.Dom y a) (h : Ev (‖x‖ ≤ ‖y‖)) : G.Dom x a := by
  cases G with
  | ordinary =>
    obtain ⟨c, hy⟩ := hy
    exact ⟨c, by evt [h, hy]; exact h.trans hy⟩
  | byScale =>
    intro ε hε
    evt [h, hy ε hε] with h hy
    exact h.trans hy

theorem trans (hx : G.Dom x a) (ha : G.Dom a b) : G.Dom x b := by
  cases G with
  | ordinary =>
    obtain ⟨c, hx⟩ := hx
    obtain ⟨d, ha⟩ := ha
    refine ⟨|c| * d, ?_⟩
    evt [hx, ha]
    rw [mul_assoc]
    exact hx.trans (mul_le_mul (le_abs_self c) ha (abs_nonneg _) (abs_nonneg _))
  | byScale K =>
    intro ε hε
    evt [hx _ (half_pos hε), ha _ (half_pos hε)] with hx ha
    conv_rhs => rw [← add_halves ε, Real.rpow_add K.pos, mul_assoc]
    exact hx.trans (mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg K.pos.le _))

theorem mono (hx : G.Dom x a) (h : Ev (|a| ≤ |b|)) : G.Dom x b :=
  hx.trans (of_le h)

theorem congr {x' : ℋ E} (hx : G.Dom x a) (h : Ev (x = x')) : G.Dom x' a :=
  hx.mono_left (h.mono fun h => le_of_eq (congrArg _ h.symm))

theorem congr_right (hx : G.Dom x a) (h : Ev (a = b)) : G.Dom x b :=
  hx.mono (h.mono fun h => le_of_eq (congrArg _ h))

theorem of_norm (h : G.Dom ‖x‖ a) : G.Dom x a :=
  h.mono_left (Ev.all (le_abs_self _))

theorem self_norm : G.Dom x ‖x‖ :=
  of_le (Ev.all (le_abs_self _))

theorem abs_right (h : G.Dom x a) : G.Dom x |a| :=
  h.mono (Ev.all (le_abs_self _))

end

theorem refl : G.Dom a a := of_le (Ev.all le_rfl)

theorem total (a b : ℋ ℝ) : G.Dom a b ∨ G.Dom b a :=
  (Ev.or_iff.mp (Ev.all (le_total |a| |b|))).imp of_le of_le

section
variable [∀ [Cur], SeminormedAddCommGroup E] {x : ℋ E}

theorem norm (h : G.Dom x a) : G.Dom ‖x‖ a :=
  h.mono_left (Ev.all (le_of_eq (norm_norm _)))

theorem neg (h : G.Dom x a) : G.Dom (-x) a :=
  h.mono_left (Ev.all (le_of_eq (norm_neg _)))

theorem zero : G.Dom (0 : ℋ E) a :=
  of_le (Ev.all (by intro; rw [norm_zero]; exact abs_nonneg _))

end

theorem const {M : Type*} [Norm M] (x : M) : G.Dom x 1 :=
  of_const (C := ‖x‖) (Ev.all (by intro; rw [abs_one, mul_one]))

private theorem mul_aux {a b c C : ℝ} (h : ‖a‖ ≤ C * |b|) :
    ‖a * c‖ ≤ C * |b * c| := by
  rw [norm_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem mul_right (h : G.Dom a b) (c : ℋ ℝ) : G.Dom (a * c) (b * c) := by
  cases G with
  | ordinary =>
    obtain ⟨C, h⟩ := h
    exact ⟨C, h.mono fun h => mul_aux h⟩
  | byScale =>
    intro ε hε
    exact (h ε hε).mono fun h => mul_aux h

theorem mul_left (h : G.Dom a b) (c : ℋ ℝ) : G.Dom (c * a) (c * b) :=
  ((h.mul_right c).congr (Ev.all (mul_comm _ _))).congr_right (Ev.all (mul_comm _ _))

theorem mul_real (h : G.Dom a b) (h' : G.Dom c d) : G.Dom (a * c) (b * d) :=
  (h.mul_right c).trans (h'.mul_left b)

theorem const_mul (h : G.Dom a b) (c : ℝ) : G.Dom (c * a) b :=
  ((const c).mul_real h).congr_right (Ev.all (one_mul _))

theorem mul [∀ [Cur], NonUnitalSeminormedRing E] {x y : ℋ E}
    (hx : G.Dom x a) (hy : G.Dom y b) : G.Dom (x * y) (a * b) :=
  (hx.norm.mul_real hy.norm).mono_left <| Ev.all <|
    le_trans (norm_mul_le _ _) (le_abs_self _)

theorem smul [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], SeminormedAddCommGroup F]
    [∀ [Cur], SMulZeroClass E F] [∀ [Cur], IsBoundedSMul E F] {x : ℋ E} {y : ℋ F}
    (hx : G.Dom x a) (hy : G.Dom y b) : G.Dom (x • y) (a * b) :=
  (hx.norm.mul_real hy.norm).mono_left <| Ev.all <|
    le_trans (norm_smul_le _ _) (le_abs_self _)

theorem max (h : G.Dom a c) (h' : G.Dom b c) : G.Dom (a ⊔ b) c := by
  rcases Ev.or_iff.mp (Ev.all (le_total a b)) with hab | hba
  · exact h'.congr (hab.mono fun h => (max_eq_right h).symm)
  · exact h.congr (hba.mono fun h => (max_eq_left h).symm)

theorem sum_bound (h : G.Dom a c) (h' : G.Dom b c) [∀ [Cur], Norm E]
    {x : ℋ E} (hx : Ev (‖x‖ ≤ a + b)) : G.Dom x c := by
  refine ((h.max h').const_mul 2).mono_left ?_
  evt [hx]
  refine hx.trans ((add_le_add (le_max_left a b) (le_max_right a b)).trans ?_)
  rw [two_mul]
  exact le_abs_self _

section
variable [∀ [Cur], SeminormedAddCommGroup E] {x y : ℋ E}

theorem add (hx : G.Dom x a) (hy : G.Dom y a) : G.Dom (x + y) a :=
  hx.norm.sum_bound hy.norm (Ev.all (norm_add_le _ _))

theorem sub (hx : G.Dom x a) (hy : G.Dom y a) : G.Dom (x - y) a :=
  hx.norm.sum_bound hy.norm (Ev.all (norm_sub_le _ _))

theorem mono_sup_left (hx : G.Dom x a) (b : ℋ ℝ) : G.Dom x (|a| ⊔ |b|) :=
  hx.mono (Ev.all ((le_max_left _ _).trans (le_abs_self _)))

theorem mono_sup_right (hx : G.Dom x b) (a : ℋ ℝ) : G.Dom x (|a| ⊔ |b|) :=
  hx.mono (Ev.all ((le_max_right _ _).trans (le_abs_self _)))

theorem add_max (hx : G.Dom x a) (hy : G.Dom y b) :
    G.Dom (x + y) (|a| ⊔ |b|) :=
  (hx.mono_sup_left _).add (hy.mono_sup_right _)

theorem sub_max (hx : G.Dom x a) (hy : G.Dom y b) :
    G.Dom (x - y) (|a| ⊔ |b|) :=
  (hx.mono_sup_left _).sub (hy.mono_sup_right _)

theorem sum {ι : Type*} (s : Finset ι) {f : ℋ (ι → E)}
    (h : ∀ i ∈ s, G.Dom (f i) a) :
    G.Dom (∑ i ∈ s, f i) a :=
  seq_sum_induction (fun x => G.Dom x a) add zero h

end

theorem pow [∀ [Cur], SeminormedRing E] [∀ [Cur], NormOneClass E]
    {x : ℋ E} (hx : G.Dom x a) (n : ℕ) :
    G.Dom (x ^ n) (a ^ n) := by
  induction n with
  | zero =>
    apply of_le
    evt []
    rw [pow_zero, pow_zero, norm_one, abs_one]
  | succ n ih =>
    exact ((ih.mul hx).congr (Ev.all (pow_succ _ _).symm)).congr_right
      (Ev.all (pow_succ _ _).symm)

/-! ## Uniformity

Call sequences dominated by 1 “limited” (relative to the gauge). The key
step `underspill` expresses that no internal predicate exactly characterizes
unlimitedness. This lets us get `uniform` constants.
-/

/-- We can pay for any domination with the loss of an unlimited factor. -/
theorem factor_big [∀ [Cur], Norm E] {x : ℋ E} (hx : G.Dom x a) (hc : ¬ G.Dom c 1) :
    Ev (‖x‖ ≤ |c| * |a|) := by
  cases G with
  | ordinary =>
    obtain ⟨C, hx⟩ := hx
    have hc' : Ev (C ≤ |c|) := by
      by_contra h
      apply hc
      use C
      evt [Ev.not_iff.mpr h] with h
      rw [abs_one, mul_one]
      exact (lt_of_not_ge h).le
    evt [hx, hc']
    exact hx.trans (mul_le_mul_of_nonneg_right hc' (abs_nonneg _))
  | byScale K =>
    obtain ⟨ε, hn⟩ := not_forall.mp hc
    obtain ⟨hε, hc⟩ := not_forall.mp hn
    evt [hx ε hε, Ev.not_iff.mpr hc] with hx hc
    rw [abs_one, mul_one] at hc
    exact hx.trans (mul_le_mul_of_nonneg_right (lt_of_not_ge hc).le (abs_nonneg _))

theorem exists_big (G : Gauge) :
    ∃ c : ℋ ℝ, ¬ G.Dom c 1 ∧ Ev (1 ≤ c) := by
  cases G with
  | ordinary =>
    refine ⟨Cur.n, ?_, ?_⟩
    · rintro ⟨C, h⟩
      obtain ⟨n, hn⟩ := exists_nat_gt C
      apply Ev.const_iff.mp
      evt [h, Ev.le_n n] with h hn'
      rw [abs_one, mul_one] at h
      exact (hn.trans_le ((Nat.cast_le.mpr hn').trans (le_abs_self _))).not_ge h
    · evt [Ev.le_n 1] with h
      simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr h
  | byScale K =>
    refine ⟨K.val, ?_, Ev.all K.one_lt.le⟩
    intro h
    apply Ev.const_iff.mp
    evt [h _ (half_pos zero_lt_one)] with h
    rw [abs_one, mul_one] at h
    exact (Real.rpow_lt_rpow_of_exponent_lt K.one_lt
      (half_lt_self zero_lt_one)).not_ge
        (by rw [Real.rpow_one]; exact (le_abs_self _).trans h)

private theorem low_choice {p : ℝ → Prop} (h : ∃ x : ℝ, 1 ≤ x ∧ p x) :
    ∃ x : ℝ, 1 ≤ x ∧ p x ∧ ∀ y, 1 ≤ y → p y → x < y + 1 := by
  let s := {x : ℝ | 1 ≤ x ∧ p x}
  have hlo : BddBelow s := ⟨1, fun _ h => h.1⟩
  obtain ⟨x, hx, hx'⟩ := exists_lt_of_csInf_lt (s := s) h (lt_add_one _)
  exact ⟨x, hx.1, hx.2, fun _ hy hp =>
    hx'.trans_le (add_le_add_left (csInf_le hlo ⟨hy, hp⟩) _)⟩

/-- Underspill across the boundary of the class of O(1) sequences for gauge G.
If an internal predicate holds at all positive unlimited values, then it holds
at some limited value ≥ 1. -/
theorem underspill {p : ℋ (ℝ → Prop)}
    (h : ∀ x : ℋ ℝ, ¬ G.Dom x 1 → Ev (1 ≤ x) → Ev (p x)) :
    ∃ x : ℋ ℝ, G.Dom x 1 ∧ Ev (1 ≤ x ∧ p x) := by
  obtain ⟨big, hbig, hbig1⟩ := exists_big G
  -- Choose an almost-least witness. If it were unlimited, one less
  -- would be unlimited too, hence also a witness — impossible.
  have hx : Ev (∃ x : ℝ, 1 ≤ x ∧ p x ∧ ∀ y, 1 ≤ y → p y → x < y + 1) := by
    evt [h big hbig hbig1, hbig1] with hp hb
    exact low_choice ⟨big, hb, hp⟩
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp hx
  refine ⟨x, ?_, hx.mono fun h => ⟨h.1, h.2.1⟩⟩
  by_contra hnot
  have hy : Ev (1 ≤ x - 1) := by
    evt [hx, (const (1 + 1 : ℝ)).factor_big hnot] with hx hz
    rw [abs_one, mul_one, abs_of_pos (zero_lt_one.trans_le hx.1)] at hz
    exact le_sub_iff_add_le.mpr ((le_abs_self _).trans hz)
  have hyn : ¬ G.Dom (x - 1) 1 :=
    fun h => hnot ((h.add refl).congr (Ev.all (sub_add_cancel ..)))
  apply Ev.const_iff.mp
  evt [hx, hy, h (x - 1) hyn hy] with hx hy hp
  exact (hx.2.2 _ hy hp).ne (sub_add_cancel ..).symm

section
variable [∀ [Cur], Norm E]

/-- A domination estimate tested at all sequences admits a single
uniform loss factor. -/
theorem uniform {I : ℋ (Type*)} [∀ [Cur], Nonempty I] {x : ℋ (I → E)}
    {a : ℋ (I → ℝ)} {p : ℋ (I → Prop)}
    (h : ∀ i : ℋ I, Ev (p i) → G.Dom (x i) (a i)) :
    ∃ c : ℋ ℝ, G.Dom c 1 ∧ Ev (1 ≤ c ∧ ∀ i, p i → ‖x i‖ ≤ c * |a i|) := by
  apply underspill (p := fun c => ∀ i, p i → ‖x i‖ ≤ c * |a i|)
  intro c hc hc1
  rw [Ev.forall_dep]
  intro i
  rw [Ev.imp_iff]
  intro hi
  evt [hc1, (h i hi).factor_big hc] with hc1 h
  rwa [abs_of_pos (zero_lt_one.trans_le hc1)] at h

/-- Realize a domination estimate with an admissible loss factor. -/
theorem factor {x : ℋ E} (h : G.Dom x a) :
    ∃ c : ℋ ℝ, G.Dom c 1 ∧ Ev (1 ≤ c ∧ ‖x‖ ≤ c * |a|) := by
  apply underspill (p := fun c => ‖x‖ ≤ c * |a|)
  intro c hc hc1
  evt [hc1, h.factor_big hc] with hc1 h
  rwa [abs_of_pos (zero_lt_one.trans_le hc1)] at h

/-- Converse to factor: use an admissible loss factor. -/
theorem apply {x : ℋ E} (hc : G.Dom c 1) (h : Ev (‖x‖ ≤ c * |a|)) :
    G.Dom x a := by
  have hca : G.Dom (c * a) a :=
    (hc.mul_right a).congr_right (Ev.all (one_mul _))
  apply hca.mono_left
  evt [h]
  rw [norm_mul]
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))

end

theorem abs_left (h : G.Dom a b) : G.Dom |a| b := h.norm

theorem ne_of_ne (h : G.Dom a b) (ha : Ev (a ≠ 0)) : Ev (b ≠ 0) := by
  obtain ⟨_, _, h⟩ := h.factor
  evt [ha, h]
  intro hb
  rw [hb, abs_zero, mul_zero] at h
  exact (norm_pos_iff.mpr ha).not_ge h.2

theorem inv_real (h : G.Dom a b) (ha : Ev (a ≠ 0)) : G.Dom b⁻¹ a⁻¹ := by
  have h' := h.mul_left (b⁻¹ * a⁻¹)
  refine (h'.congr ?_).congr_right ?_
  · evt [ha]
    rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
  · evt [h.ne_of_ne ha] with hb
    rw [mul_comm b⁻¹, mul_assoc, inv_mul_cancel₀ hb, mul_one]

theorem mul_cancel_right (h : G.Dom (a * c) (b * c)) (hc : Ev (c ≠ 0)) :
    G.Dom a b :=
  ((h.mul_right (c⁻¹)).congr (hc.mono fun hc => mul_inv_cancel_right₀ hc _)).congr_right
    (hc.mono fun hc => mul_inv_cancel_right₀ hc _)

end Gauge.Dom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
