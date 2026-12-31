module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Extract
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Tame

/-!
Algebraic triangular trace: coefficient extraction after substitution of
internal variables by lower-rank polynomials, via matching powers and
coefficients in all variables. Includes an explicit truncation bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open MvPolynomial

namespace Trace

variable {p : ℕ} [Fact p.Prime]

local notation "R" => Poly p Var

def sub (x : Var) (F : Poly p Var) : Poly p Var →ₐ[QpBar p] Poly p Var :=
  bind₁ fun y ↦ if y = x then F else X y

lemma sub_X (x) (F : R) (y) :
    sub x F (X y) = if y = x then F else X y := bind₁_X_right ..

variable {x : Var} {F P B : Poly p Var} {a : Var →₀ ℕ} {N : ℕ}

private lemma slot_pow
    (hF : Uses F {y | y ≠ x}) (hB : Uses B {y | y ≠ x})
    (hP : Uses P {y | y ≠ x}) (ha : a x = 0) (m : Fin (N+1)) :
    (sub x F (X x ^ m.val * P) * B).coeff a =
      ∑ n : Fin (N+1), (X x ^ m.val * P * (F ^ n.val * B)).coeff
        (a + Finsupp.single x n.val) := by
  have hfix : sub x F P = P := hP.fixed fun y hy ↦ (sub_X ..).trans (ite_eq_right hy)
  have hX : Uses (X x ^ m.val : R) {x} := Uses.pow (by simp) _
  have he (n : Fin (N+1)) : (X x ^ m.val * P * (F ^ n.val * B)).coeff
      (a + Finsupp.single x n.val) =
      if m = n then (F ^ n.val * P * B).coeff a else 0 := by
    rw [show X x ^ m.val * P * (F ^ n.val * B) =
        F ^ n.val * P * B * X x ^ m.val by ac_rfl]
    rw [((hF.pow _).mul hP |>.mul hB).coeff_mul hX]
    · simp [X_pow_eq_monomial, coeff_monomial, Fin.ext_iff,Finsupp.single_injective _ |>.eq_iff]
    · simp
    · simpa [on_iff]
    · exact on_iff.mpr fun _ hy ↦ Finsupp.single_eq_of_ne hy
  rw [map_mul,map_pow,sub_X,ite_eq_left rfl,hfix]
  simp only [he,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

lemma slot (hF : Uses F {y | y ≠ x}) (hB : Uses B {y | y ≠ x})
    (ha : a x = 0) (hN : P.totalDegree ≤ N) :
    (sub x F P * B).coeff a =
      ∑ n : Fin (N+1), (P * (F ^ n.val * B)).coeff (a + Finsupp.single x n.val) := by
  rw [P.as_sum]
  simp only [map_sum,Finset.sum_mul,coeff_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hm := degreeOf_le_iff.mp ((degreeOf_le_totalDegree P x).trans hN) d hd
  let Q := monomial (d.erase x) (P.coeff d)
  have hQ : Uses Q {y | y ≠ x} := uses_monomial fun y hy h ↦ by
    subst y
    simp at hy
  rw [show monomial d (P.coeff d) = X x ^ (d x) * Q by
    simp [Q,X_pow_eq_monomial,Finsupp.single_add_erase]]
  exact slot_pow hF hB hQ ha ⟨_,Nat.lt_succ_of_le hm⟩

variable {I : Type} [Fintype I] [DecidableEq I]

def loop (x : I → Var) (F : I → R) (a : Ix) (N : ℕ) (P : R) :=
  ∑ d : I → Fin (N+1), (P * ∏ i, (F i) ^ (d i).val).coeff
    (a + ∑ i, Finsupp.single (x i) (d i).val)

private lemma loop_elim (x : I → Var) (F : I → R) (w : I)
    (hx : Function.Injective x) (ha : a (x w) = 0)
    (hF : ∀ i, Uses (F i) {y | y ≠ x w}) (hN : P.totalDegree ≤ N) :
    loop x F a N P = loop (fun i : {i // i ≠ w} ↦ x i) (fun i ↦ F i) a N
      (sub (x w) (F w) P) := by
  let A (d : {i // i ≠ w} → Fin (N+1)) : Ix :=
    a + ∑ i : {i // i ≠ w}, Finsupp.single (x i) (d i).val
  let B (d : {i // i ≠ w} → Fin (N+1)) := ∏ i : {i // i ≠ w}, (F i) ^ (d i).val
  trans ∑ j : Fin (N+1) × ({i // i ≠ w} → Fin (N+1)),
    (P * (F w ^ j.1.val * B j.2)).coeff (A j.2 + Finsupp.single (x w) j.1.val)
  · refine Fintype.sum_equiv (Equiv.piSplitAt w _) _ _ (fun d ↦ ?_)
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ w,
      Fintype.sum_eq_add_sum_subtype_ne _ w,
      add_comm (Finsupp.single (x w) _), ← add_assoc]
    rfl
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun d _ ↦ (slot (a := A d) (B := B d) (hF w)
    (uses_prod fun i _ ↦ (hF i).pow _) ?_ hN).symm)
  unfold A
  rw [Finsupp.add_apply,Finsupp.finsetSum_apply,ha,zero_add]
  exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne (hx.ne i.property).symm

/-- Matching exponents on internal variables effects triangular substitution.
`S` external, `x i` internal; `F i` replacement polynomials using only
lower-rank internal variables and external variables; `u` computed values. -/
theorem trace_coeff {α : Type} [LinearOrder α] (S : Set Var)
    (u : Poly p Var →ₐ[QpBar p] Poly p Var) (hs : ∀ y ∈ S, u (X y) = X y)
    (x : I → Var) (F : I → R) (r : I → α)
    (hx : Function.Injective x) (hd : ∀ i, x i ∉ S)
    (hu : ∀ i, u (X (x i)) = u (F i))
    (hF : ∀ i, Uses (F i) (S ∪ x '' {j | r j < r i}))
    (ha : ∀ i, a (x i) = 0) (hP : Uses P (S ∪ Set.range x))
    (D : ℕ) (hD : ∀ i, (F i).totalDegree ≤ D)
    (hN : P.totalDegree * (D+1)^Fintype.card I ≤ N) :
    (u P).coeff a = loop x F a N P := by
  generalize hc : Fintype.card I = c at hN
  induction c generalizing I P with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hc
    rw [Set.range_eq_empty, Set.union_empty] at hP
    rw [hP.fixed hs]
    simp [loop]
  | succ c ih =>
    have := Fintype.card_pos_iff.mp ((Nat.succ_pos c).trans_eq hc.symm)
    obtain ⟨w,_,hw⟩ := Finset.univ.exists_max_image r Finset.univ_nonempty
    have ne {i j} (h : r j < r i) : j ≠ w := fun he ↦
      (h.trans_le (hw _ (Finset.mem_univ _))).ne (congrArg r he)

    have hFw (i) : Uses (F i) {y | y ≠ x w} := by
      apply (hF i).mono
      rintro y (hy | ⟨j,hj,rfl⟩)
      · exact fun he ↦ hd w (he ▸ hy)
      · exact hx.ne (ne hj)
    have uc : u = u.comp (sub (x w) (F w)) := by
      apply MvPolynomial.algHom_ext
      intro y
      rw [AlgHom.comp_apply,sub_X]
      split
      · subst y; exact hu _
      · rfl
    rw [uc, AlgHom.comp_apply, loop_elim x F w hx (ha _) hFw
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans hN)]
    refine ih _ _ (fun i : {i // i ≠ w} ↦ r i) (hx.comp Subtype.val_injective)
      (fun _ ↦ hd _) (fun _ ↦ hu _) ?_ (fun _ ↦ ha _) ?_ (fun _ ↦ hD _) ?_ ?_
    · intro i
      refine (hF i).mono (Set.union_subset_union_right S ?_)
      rintro _ ⟨j,hj,rfl⟩
      exact ⟨⟨j,ne hj⟩,hj,rfl⟩
    · refine hP.map (fun y hy ↦ ?_)
      rw [sub_X]
      split
      · refine (hF w).mono ?_
        rintro z (hz | ⟨j,hj,rfl⟩)
        · exact .inl hz
        · exact .inr ⟨⟨j,ne hj⟩,rfl⟩
      next hne =>
        apply uses_X.mpr
        rcases hy with hy|⟨i,rfl⟩
        · exact .inl hy
        · exact .inr ⟨⟨i,ne_of_apply_ne _ hne⟩,rfl⟩
    · simp [hc]
    · rw [pow_succ',← mul_assoc] at hN
      refine Nat.le_trans (Nat.mul_le_mul_right _ (degree_bind_on uses_univ ?_)) hN
      intro y _
      split
      · exact (hD _).trans (Nat.le_succ _)
      · simp

/-- Coefficient factorization on disjoint slices. -/
lemma slices {E : Type} (y : E → Var → Var) (hy : Function.Injective (Function.uncurry y))
    (S : Finset E) (P : E → R) (a : E → Ix) :
    (∏ e ∈ S, rename (y e) (P e)).coeff (∑ e ∈ S, (a e).mapDomain (y e)) =
      ∏ e ∈ S, (P e).coeff (a e) := by
  classical
  have hu (e) : Uses (rename (y e) (P e)) (Set.range (y e)) :=
    uses_univ.rename fun _ _ ↦ Set.mem_range_self _
  have ha (e) : On ((a e).mapDomain (y e)) (Set.range (y e)) :=
    on_iff.mpr (Finsupp.mapDomain_of_notMem_range _)
  induction S using Finset.induction_on with
  | empty => simp
  | insert e S he ih =>
    let T := (Set.range (y e))ᶜ
    have ht (d) (hd : d ∈ S) : Set.range (y d) ⊆ T := by
      rintro _ ⟨x,rfl⟩ ⟨z,h⟩
      have := @hy (e,z) (d,x) h
      exact he ((show e = d from congrArg Prod.fst this) ▸ hd)
    have hinj : Function.Injective (y e) :=
      fun x z h ↦ congrArg Prod.snd (@hy (e,x) (e,z) h)
    rw [Finset.sum_insert he,Finset.prod_insert he,Finset.prod_insert he,
      (hu e).coeff_mul (T := T),ih,coeff_rename_mapDomain _ hinj]
    · exact uses_prod fun d hd ↦ (hu d).mono (ht d hd)
    · exact disjoint_compl_right
    · exact ha e
    · refine on_iff.mpr fun x hx ↦ ?_
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun d hd ↦ ((ha d).mono (ht d hd)).zero hx

end Trace
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
