module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DworkTrace.Val
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Ghost

/-!
# Uniform overconvergence and ghost integration
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- Gauss bound at radius p. -/
def Bound (n : ℤ) (P : ℚ_[p][X]) : Prop := ∀ j : ℕ, Prec (n+j) (P.coeff j)

namespace Bound

variable {n m : ℤ} {P Q : ℚ_[p][X]}

lemma weaken (h : Bound n P) (le : m ≤ n) : Bound m P :=
  fun j => (h j).weaken (by omega)

lemma add (h : Bound n P) (k : Bound n Q) : Bound n (P+Q) := by
  intro j; rw [coeff_add]; exact (h j).add (k j)

lemma neg (h : Bound n P) : Bound n (-P) := by
  intro j; rw [coeff_neg]; exact (h j).neg

lemma sub (h : Bound n P) (k : Bound n Q) : Bound n (P-Q) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma mul (h : Bound n P) (k : Bound m Q) : Bound (n+m) (P*Q) := by
  intro j; rw [coeff_mul]
  refine Prec.sum fun a ha => ((h a.1).mul (k a.2)).weaken ?_
  rw [Finset.mem_antidiagonal] at ha; omega

lemma zero : Bound n (0 : ℚ_[p][X]) := by
  intro j; rw [coeff_zero]; exact Prec.zero

lemma const {x : ℚ_[p]} (h : Prec n x) : Bound n (C x) := by
  intro j; rw [coeff_C]; split
  · subst j; simpa
  · exact Prec.zero

lemma one : Bound 0 (1 : ℚ_[p][X]) := by simpa using const (Prec.one (p:=p))

lemma var : Bound (-1) (X : ℚ_[p][X]) := by
  intro j; rw [coeff_X]; split
  · subst j; exact Prec.one
  · exact Prec.zero

variable {ι : Type*} {s : Finset ι} {f : ι → ℚ_[p][X]}

lemma sum (h : ∀ i ∈ s, Bound n (f i)) : Bound n (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma prod {w : ι → ℤ} (h : ∀ i ∈ s, Bound (w i) (f i)) :
    Bound (∑ i ∈ s, w i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty,Finset.sum_empty]; exact one
  | insert i s ni ih =>
    rw [Finset.prod_insert ni, Finset.sum_insert ni]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

lemma exists_bound (P : ℚ_[p][X]) : ∃ n, Bound n P := by
  obtain ⟨n,hn⟩ := (P.support.finite_toSet.image (fun j => (P.coeff j).valuation - j)).bddBelow
  exact ⟨n, fun j nz => le_sub_iff_add_le.mp (hn ⟨j, mem_support_iff.mpr nz,rfl⟩)⟩

lemma eval_aux (h : ∀ j, Prec n (P.coeff j)) {x : ℚ_[p]} (hx : Prec 0 x) :
    Prec n (P.eval x) := by
  rw [eval_eq_sum, Polynomial.sum]
  exact Prec.sum fun j _ => ((h j).mul (hx.pow j)).weaken (by simp)

lemma eval (h : Bound n P) {x : ℚ_[p]} (hx : Prec 0 x) : Prec n (P.eval x) :=
  eval_aux (fun j => (h j).weaken (by omega)) hx

end Bound


/--
If a normalized fraction has ghosts zero to precision 3d−j, and
its numerator and denominator have uniform Gauss bounds C, they
agree on the unit disk to precision C+d. Only ghosts with j ≤ d
are needed in the proof.
-/
theorem integrate (R : PolyFrac ℚ_[p]) (d : ℕ) (C : ℤ)
    (num : Bound C R.num) (den : Bound C R.den)
    (ghost : ∀ j : ℕ, Prec (3*(d:ℤ)-j) (R.ghost j))
    {x : ℚ_[p]} (hx : Prec 0 x) :
    Prec (C+d) (R.num.eval x - R.den.eval x) := by
  have low (j : ℕ) (le : j ≤ d) (pos : 0 < j) :
      Prec d (PowerSeries.coeff j R.series) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => omega
      | succ j =>
        refine Prec.cancel (n:=2*(d:ℤ)) (y:=(j.succ:ℚ_[p])) ?_ (NeZero.ne _) ?_
        · rw [Nat.cast_succ,R.ghost_recurrence]
          refine Prec.sum fun a ha => ?_
          rw [Finset.mem_antidiagonal] at ha
          have c : Prec 0 (PowerSeries.coeff a.2 R.series) := by
            by_cases h : a.2=0
            · simpa [h] using Prec.one (p:=p)
            · exact (ih a.2 (by omega) (by omega) (by omega)).weaken (by omega)
          exact ((ghost _).mul c).weaken (by omega)
        · rw [Padic.valuation_natCast]
          have : padicValNat p j.succ ≤ j.succ := (padicValNat_le_nat_log _).trans (Nat.log_le_self ..)
          omega
  rw [← eval_sub]
  refine Bound.eval_aux (fun j => ?_) hx
  by_cases high : d ≤ j
  · exact ((num.sub den) j).weaken (by omega)
  have eq : (R.series - 1) * R.den =
      ((R.num - R.den : ℚ_[p][X]) : PowerSeries ℚ_[p]) := by
    rw [sub_mul,one_mul,R.series_den,coe_sub]
  rw [← coeff_coe, ← eq, PowerSeries.coeff_mul]
  refine Prec.sum fun a ha => ?_
  rw [Finset.mem_antidiagonal] at ha
  have c : Prec d (PowerSeries.coeff a.1 (R.series - 1)) := by
    by_cases h : a.1=0
    · simp [h,Prec.zero]
    · rw [map_sub, PowerSeries.coeff_one, ite_eq_right h,sub_zero]
      exact low a.1 (by omega) (by omega)
  rw [coeff_coe]
  exact (c.mul (den _)).weaken (by omega)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
