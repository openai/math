module

public import OAI.NumberTheory.HeckeWeil.Prism.Root

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T Bell MvPolynomial

variable {K : Type} [Field K] {T : Tariff K} [Quiet T]
variable {P : Price Site T}
variable {A : Type} [CommRing A] [Algebra K A]
variable {Y : Type}

/-- Translate variables. -/
def roll (z : Y → A) : MvPolynomial Y A →ₐ[A] MvPolynomial Y A :=
  aeval fun i => X i + C (z i)

@[simp] lemma roll_X (z : Y → A) (i) : roll z (X i) = X i + C (z i) := aeval_X ..

lemma roll_add (y z : Y → A) : roll (y + z) = (roll y).comp (roll z) := by
  ext; simp [add_assoc]

section

variable [DecidableEq Y]

private lemma roll_single_zero (i : Y) (z : A) (e : Y →₀ ℕ) (a : A) (he : e i = 0) :
    roll (Pi.single i z) (monomial e a) = monomial e a := by
  have base : roll (0 : Y → A) = AlgHom.id A _ := by ext; simp
  change _ = AlgHom.id A _ (monomial e a)
  rw [← base]
  rw [roll, roll, aeval_monomial, aeval_monomial]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j; simp [he]
  · simp [h]

private lemma roll_single (i : Y) (z : A) (e : Y →₀ ℕ) (a : A) :
    roll (Pi.single i z) (monomial e a) =
      ∑ n ∈ Finset.range (e i + 1), monomial (e - Finsupp.single i n)
        ((e i).choose n * (a * z ^ n)) := by
  conv_lhs =>
    rw [show monomial e a = monomial (e.erase i) a * X i ^ e i by
      rw [X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, Finsupp.erase_add_single]]
  rw [map_mul, roll_single_zero _ _ _ _ (by simp), map_pow, roll_X, Pi.single_eq_same,
    add_comm (X i), add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← map_pow, X_pow_eq_monomial, C_mul_monomial, mul_one,
    ← mul_assoc, MvPolynomial.monomial_mul_monomial, mul_comm, ← map_natCast (C (σ := Y) (R := A)), C_mul_monomial]
  congr 2
  ext j
  by_cases h : i = j
  · subst j; simp
  · simp [Ne.symm h]

omit [DecidableEq Y] in
private lemma step_fin (p : MvPolynomial Y A) (d : Y →₀ ℕ) (i : Y) :
    {n | p.coeff (d + Finsupp.single i n) ≠ 0}.Finite := by
  refine (p.support.finite_toSet.image (fun e => e i - d i)).subset ?_
  exact fun n h => ⟨_, mem_support_iff.mpr h, by simp⟩

lemma roll_coeff (p : MvPolynomial Y A) (i : Y) (z : A) (d : Y →₀ ℕ) :
    (roll (Pi.single i z) p).coeff d =
      ∑ᶠ n, (d i + n).choose n * (p.coeff (d + Finsupp.single i n) * z ^ n) := by
  have h (q : MvPolynomial Y A) : Function.HasFiniteSupport
      (fun n => (d i + n).choose n * (q.coeff (d + Finsupp.single i n) * z ^ n)) :=
    (step_fin q d i).subset fun n hn e => hn (by dsimp; rw [e, zero_mul, mul_zero])
  induction p using induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_mul, mul_add]
    -- add distributes through
    exact (finsum_add_distrib (h p) (h q)).symm
  | monomial e a =>
    rw [roll_single, coeff_sum, finsum_eq_sum_of_support_subset]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have le : Finsupp.single i n ≤ e :=
        Finsupp.single_le_iff.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      simp only [coeff_monomial, tsub_eq_iff_eq_add_of_le le]
      split
      · rename_i he; subst e; simp
      · simp
    · rintro n hn
      by_cases eqn : e = d + Finsupp.single i n
      · subst e; simp
      · exact (hn (by simp [coeff_monomial, eqn])).elim

end

lemma shade_natCast (n : ℕ) : 0 ≤ shade T (n : K) := by
  apply mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr T.pos.le)
  apply Real.log_nonpos (T.abv.nonneg _)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (T.ultra Quiet.ultra _ _).trans (max_le ih (by simp))

variable [SaleAPI] [Fintype Y]

variable (r : Y → Pair Site)

private lemma bill_roll_step [DecidableEq Y] (i : Y) (z : A) (x : Bell P (MvPolynomial Y A)) :
    bill r (x.send ((roll (Pi.single i z)).restrictScalars K)) ≤
      bill r x * tap P z (r i) := by
  cases x; rename_i F
  rw [send_bell, bill_bell, bill_bell, tap, ← bell_mul]
  let D := (Y →₀ ℕ) × F.X
  refine bell_push (I := D × ℕ)
    (fun p => ((p.1.1 + Finsupp.single i p.2, p.1.2), p.2)) Prod.fst
    (r i).site (fun p => (p.1.1 i + p.2).choose p.2) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨d, x⟩, m⟩ ⟨⟨e, y⟩, n⟩ h
    obtain ⟨h, rfl⟩ := Prod.mk.inj h
    obtain ⟨h, rfl⟩ := Prod.mk.inj h
    obtain rfl : d = e := add_right_cancel h
    rfl
  · rintro ⟨⟨(d : Y →₀ ℕ), x⟩, (n : ℕ)⟩ _ h
    obtain ⟨⟨⟨e, y⟩, m⟩, he⟩ := h (r i).site
    obtain rfl : n = m := he.2 rfl
    have hi : d i = (e + Finsupp.single i n) i := he.1.1 i rfl
    have le : Finsupp.single i n ≤ d := by simp [Finsupp.single_le_iff, hi]
    exact ⟨((d - Finsupp.single i n, x), n),
      Prod.ext (Prod.ext (tsub_add_cancel_of_le le) rfl) rfl⟩
  · rintro b p q h
    refine ⟨fun j hj => ?_, h.1.2⟩
    have e : (p.1.1 + Finsupp.single i p.2) j = (q.1.1 + Finsupp.single i q.2) j :=
      h.1.1 j hj
    change p.1.1 j = q.1.1 j
    by_cases eqn : i = j
    · subst j; simpa [show p.2 = q.2 from h.2 hj] using e
    · simpa [eqn] using e
  · intro p q h
    have e : (p.1.1 + Finsupp.single i p.2) i = (q.1.1 + Finsupp.single i q.2) i :=
      h.1.1 i rfl
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at e
    rw [e, show p.2 = q.2 from h.2 rfl]
  · intro (y : D)
    refine ((step_fin (F.val y.2) y.1 i).image (Prod.mk y)).subset ?_
    rintro ⟨y', n⟩ ⟨rfl, _, hne⟩
    exact ⟨n, left_ne_zero_of_mul hne, rfl⟩
  · intro (y : D)
    change (roll (Pi.single i z) (F.val y.2)).coeff y.1 = _
    rw [roll_coeff]
    refine finsum_inj (fun n => ⟨(y, n), rfl⟩)
      (fun _ _ h => (Prod.mk.inj (Subtype.mk.inj h)).2) ?_ ?_
    · rintro ⟨⟨_, n⟩, rfl⟩ _
      exact ⟨n, rfl⟩
    · intro n; rw [Algebra.smul_def, map_natCast]; rfl
  · rintro ⟨⟨d, x⟩, n⟩ _ _
    rw [add_zero]
    apply le_add_of_le_of_nonneg _ (shade_natCast _)
    change coeffFee r d + F.s x ≤ coeffFee r (d + Finsupp.single i n) + F.s x + n * (r i).b
    rw [coeffFee_add, coeffFee_single]; exact le_of_eq (by ring)

/-- Rolling by signals available at roots. -/
lemma bill_roll (x : Bell P A) (z : Y → A) (h : ∀ i, x.Has (z i) (r i))
    (w : Bell P (MvPolynomial Y A)) :
    bill r (w.send ((roll z).restrictScalars K)) * x ≤ bill r w * x := by
  classical
  rw [← Finset.univ_sum_single z]
  suffices ∀ s : Finset Y, bill r (w.send ((roll
    (∑ i ∈ s, Pi.single i (z i))).restrictScalars K)) * x ≤ bill r w * x from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, show roll 0 = AlgHom.id A (MvPolynomial Y A) by ext; simp]
    cases w
    rw [send_bell]
    exact le_rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, roll_add, show ∀ f g : MvPolynomial Y A →ₐ[A] MvPolynomial Y A,
      (f.comp g).restrictScalars K = (f.restrictScalars K).comp (g.restrictScalars K) from
        fun _ _ => rfl, ← send_comp]
    exact (mul_le_mul_left (bill_roll_step r i (z i) _) x).trans (by
      rw [mul_right_comm]; rw [mul_assoc, (h i).tap_eq]; exact ih)

end OAI.NumberTheory.HeckeWeil.Prism
