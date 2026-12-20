module
public import OAI.NumberTheory.EllipticRank.Apex.Register
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial Finset

variable {K I σ : Type} [Fintype I]

namespace Reg

/-- Totals. -/
def grade : ((I × σ) →₀ ℕ) →+ (σ → ℕ) where
  toFun a s := ∑ i, a (i,s)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [sum_add_distrib]

lemma grade_unit {s : σ} (i j : I) :
    grade (Finsupp.single (i,s) 1) = grade (Finsupp.single (j,s) 1) := by
  ext t
  by_cases e : s = t <;> simp [grade, Finsupp.single_apply, e]

variable {D : σ → ℕ} [Fintype σ]

@[simp] lemma grade_expo (m : Reg I D) : grade m.expo = D := by
  ext s; simpa [grade] using (m s).total

lemma range_expo {a : (I × σ) →₀ ℕ} (h : grade a = D) :
    ∃ m : Reg I D, m.expo = a := by
  refine ⟨fun s => ⟨fun i => a (i,s), congrFun h s⟩, ?_⟩
  ext ⟨i, s⟩; rw [expo_apply]

variable [CommSemiring K]

/-- Register monomial. -/
def mon (m : Reg I D) : MvPolynomial (I × σ) K :=
  monomial m.expo 1

lemma coeff_mon (m n : Reg I D) :
    (m.mon (K := K)).coeff n.expo = if n = m then 1 else 0 := by
  by_cases h : n = m
  · simp [mon, coeff_monomial, h]
  simp [mon, coeff_monomial, expo_inj.eq_iff, h, Ne.symm h]

lemma mon_prod (m : Reg I D) :
    m.mon (K := K) = ∏ s, ∏ i, X (i,s) ^ (m s i) := by
  rw [mon, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type, prod_comm]
  simp

lemma mon_pure (o : I) :
    (pure D o).mon (K := K) = ∏ s, X (o,s) ^ (D s) := by
  rw [mon_prod]
  refine prod_congr rfl fun s _ => ?_
  rw [prod_eq_single_of_mem o (mem_univ _) (fun i _ h => by
    rw [pure, Parts.whole_ne (Ne.symm h), pow_zero]), pure, Parts.whole_self]

end Reg

/-- Compare `induction_add_single_one` in
`OAI.NumberTheory.Transcendence/Shared/MvPolynomial/Hasse` (duplicate lemma; even
proof very similar, apparently independently written). -/
@[elab_as_elim]
lemma exp_induction {P : (σ →₀ ℕ) → Prop} (a)
    (zero : P 0) (step : ∀ a i, P a → P (a + Finsupp.single i 1)) : P a := by
  induction a using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n a _ h ih =>
    clear h
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h

/-- Two integral involutions, each preserving slots. `pos` records whether we
want the second ("expanding") one. -/
structure Tilt (I : Type) where
  o : I
  pos : Bool

namespace Tilt

variable (t : Tilt I) [Field K]

local notation "R" => MvPolynomial (I × σ) K

def rule (i : I) (s : σ) : R :=
  if t.pos then
    if i = t.o then ∑ j, X (j,s) else -X (i,s)
  else
    if i = t.o then X (t.o,s) else X (t.o,s) + -X (i,s)

/-- Polynomial substitution. -/
def act : R →ₐ[K] R := MvPolynomial.aeval fun a => t.rule a.1 a.2

lemma var (i : I) (s : σ) : t.act (X (i,s) : R) = t.rule i s := by
  rw [act, MvPolynomial.aeval_X]

/-- Variable maps to signed sum within its slot. -/
lemma closed (P : R → Prop) (add : ∀ x y, P x → P y → P (x + y))
    (neg : ∀ x, P x → P (-x))
    (i : I) (s : σ) (ok : ∀ j, P (X (j,s))) : P (t.act (X (i,s))) := by
  rw [var, rule]
  have z : P 0 := by simpa using add _ _ (ok i) (neg _ (ok i))
  split_ifs
  · exact sum_induction _ _ add z fun j _ => ok j
  · exact neg _ (ok i)
  · exact ok _
  · exact add _ _ (ok _) (neg _ (ok i))

lemma act_act (p : R) : t.act (t.act p) = p := by
  suffices t.act.comp t.act = AlgHom.id K R from DFunLike.congr_fun this p
  apply MvPolynomial.algHom_ext
  rintro ⟨i,s⟩
  rw [AlgHom.id_apply, AlgHom.comp_apply]
  by_cases h : t.pos ∧ i = t.o
  · rcases h with ⟨hp, rfl⟩
    rw [var, rule, ite_eq_left hp, ite_eq_left rfl, map_sum, ← add_sum_erase _ _ (mem_univ t.o)]
    rw [sum_congr rfl (g := fun j => -X (j,s)) (fun j hj => by
      rw [var, rule, ite_eq_left hp, ite_eq_right (mem_erase.mp hj).1])]
    rw [var, rule, ite_eq_left hp, ite_eq_left rfl, ← add_sum_erase _ _ (mem_univ t.o),
      sum_neg_distrib]
    simp
  · by_cases hp : t.pos
    · simp [var, rule, hp, show i ≠ t.o from fun e => h ⟨hp, e⟩]
    by_cases e : i = t.o <;> simp [var, rule, hp, e]

open Reg

/-- Preserves multidegree; matrix elements integral in valuation. -/
lemma coeff_guard (a b : (I × σ) →₀ ℕ) :
    (grade a ≠ grade b → (t.act (monomial a 1 : R)).coeff b = 0) ∧
    ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → v ((t.act (monomial a 1)).coeff b) ≤ 1 := by
  induction a using exp_induction generalizing b with
  | zero =>
    rw [show (monomial 0 1 : R) = 1 by rfl, map_one, coeff_one]
    split
    · subst b; simp
    · simp
  | step a k ih =>
    rcases k with ⟨i,s⟩
    rw [show (monomial (a + Finsupp.single (i,s) 1) 1 : R) =
      monomial a 1 * X (i,s) by rw [X, MvPolynomial.monomial_mul_monomial, one_mul], map_mul]
    let p : R := t.act (monomial a 1)
    let G := grade (a + Finsupp.single (i,s) 1)
    refine t.closed (fun q =>
      (G ≠ grade b → (p * q).coeff b = 0) ∧
      ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → v ((p * q).coeff b) ≤ 1)
      ?_ ?_ i s ?_
    · intro x y X Y
      simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact ⟨fun ne => by rw [X.1 ne, Y.1 ne, add_zero],
        fun v hv => (hv ..).trans (max_le (X.2 v hv) (Y.2 v hv))⟩
    · intro x X
      rw [mul_neg, coeff_neg]
      exact ⟨fun ne => by rw [X.1 ne, neg_zero],
        fun v hv => by rw [v.map_neg]; exact X.2 v hv⟩
    · intro j
      rw [coeff_mul_X']
      split
      next h =>
        refine ⟨fun ne => (ih _).1 ?_, (ih _).2⟩
        intro e
        apply ne
        rw [show G = grade a + grade (Finsupp.single (i,s) 1) by exact map_add ..,
          e, grade_unit i j, ← map_add, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
            (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)))]

      · simp

variable [Fintype σ] {D : σ → ℕ}

-- Matrix introduced later; coefficients here.
def entry (m n : Reg I D) : K := (t.act n.mon).coeff m.expo

lemma act_mon (m : Reg I D) :
    t.act m.mon = ∑ n, (t.entry n m : K) • n.mon (K := K) := by
  ext a
  rw [coeff_sum]
  by_cases h : grade a = D
  · obtain ⟨n, rfl⟩ := range_expo h
    simp [coeff_mon, entry]
  rw [Reg.mon, (t.coeff_guard _ _).1 (by simpa using Ne.symm h)]
  symm
  refine sum_eq_zero fun n _ => ?_
  rw [coeff_smul, Reg.mon, coeff_monomial, ite_eq_right, smul_zero]
  rintro rfl; exact h (grade_expo n)

lemma square (m n : Reg I D) :
    ∑ l, t.entry m l * t.entry l n = if m = n then (1 : K) else 0 := by
  rw [← coeff_mon, ← t.act_act (n.mon (K := K)), t.act_mon n, map_sum, coeff_sum]
  exact sum_congr rfl fun l _ => by rw [map_smul, coeff_smul, smul_eq_mul, mul_comm]; rfl

omit [Fintype σ] in
lemma off_axis (o : I) {n : Reg I D} (h : n ≠ Reg.pure D o) :
    ∃ s i, o ≠ i ∧ n s i ≠ 0 := by
  by_contra! hn
  apply h; ext s i
  by_cases hi : o = i
  · subst i
    rw [Reg.pure, Parts.whole_self]
    exact (sum_eq_single_of_mem o (mem_univ _) (fun j _ ne =>
      hn s j (Ne.symm ne))).symm.trans (n s).total
  rw [Reg.pure, Parts.whole_ne hi, hn s i hi]

/-- First tilt: row at pure monomial all ones. -/
lemma ones (h : t.pos = false) (m : Reg I D) :
    (t.entry (Reg.pure D t.o) m : K) = 1 := by
  let f : R →ₐ[K] K := MvPolynomial.aeval fun j => if t.o = j.1 then 1 else 0
  have collapse (s i) : f (t.act (X (i,s))) = 1 := by
    by_cases hi : i = t.o <;> simp [var, rule, h, hi, f, eq_comm]
  have hit : f ((Reg.pure D t.o).mon) = 1 := by simp [mon_pure, f]
  have miss (n : Reg I D) (ne : n ≠ Reg.pure D t.o) : f n.mon = 0 := by
    obtain ⟨s, i, hi, hz⟩ := off_axis _ ne
    rw [mon_prod, map_prod]
    apply prod_eq_zero (mem_univ s)
    rw [map_prod]
    apply prod_eq_zero (mem_univ i)
    simp [f, hi, zero_pow hz]
  have lhs : f (t.act m.mon) = 1 := by simp [mon_prod, collapse]
  rw [t.act_mon, map_sum, sum_eq_single_of_mem (Reg.pure D t.o) (mem_univ _) (fun n _ ne => by
    rw [map_smul, miss n ne, smul_zero]), map_smul, hit, smul_eq_mul, mul_one] at lhs
  exact lhs

private lemma parts_sum {S : Type} [CommSemiring S] (x : I → S) (n : ℕ) :
    (∑ i, x i) ^ n = ∑ p : Parts I n, (Nat.multinomial univ p : S) * ∏ i, x i ^ p i := by
  rw [sum_pow_eq_sum_piAntidiag]
  symm
  exact sum_bij (fun p _ => p.val)
    (fun p _ => mem_piAntidiag.mpr ⟨p.total, by simp⟩)
    (fun _ _ _ _ => Parts.ext)
    (fun f hf => ⟨⟨f,(mem_piAntidiag.mp hf).1⟩, mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Second tilt: column at pure monomial has multinomial coefficients. -/
lemma expands (h : t.pos) (m : Reg I D) :
    (t.entry m (Reg.pure D t.o) : K) = m.mult := by
  have action (s : σ) : t.act (X (t.o,s) : R) = ∑ i, X (i,s) := by simp [var, rule, h]
  have whole : t.act ((Reg.pure D t.o).mon) =
      ∑ n : Reg I D, (n.mult : K) • n.mon (K := K) := by
    rw [mon_pure, map_prod]
    simp_rw [map_pow, action, parts_sum]
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun n _ => by
      rw [prod_mul_distrib, smul_eq_C_mul, mon_prod, map_natCast, Reg.mult, Nat.cast_prod]
  rw [entry, whole, coeff_sum]
  simp [coeff_mon]

end Tilt
end OAI.NumberTheory.EllipticRank.Apex
