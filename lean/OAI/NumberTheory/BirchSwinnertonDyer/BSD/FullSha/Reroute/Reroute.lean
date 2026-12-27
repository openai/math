module

public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Rerouting over an open in the parameter line
For d puncturing the line (but not at 0), we consider the roots s of
s^n = d(v·s) for n positive, v running over the whole line. The parameter
r=v·s avoids the punctures. If d and n are well chosen, the ramification is
simple enough for our purposes.

To avoid triple roots we want to miss finitely many critical values,
including in almost all reductions. Slick trick to capture that by
an annihilating polynomial: take product of examples where individual
candidate annihilators fail; the value in that product ring is algebraic,
contradiction (`obstruction`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

namespace Reroute

open Polynomial

variable {R S : Type} [CommRing R] [CommRing S]

def test (d : R[X]) (n : ℕ) (v : R) : R[X] :=
  X ^ n - d.comp (C v * X)

structure Tame (d : R[X]) (n : ℕ) : Prop where
  bound : d.natDegree < n
  char : IsUnit (n : R)
  start : IsUnit (d.eval 0)
  simple {F : Type} [Field F] (i : R →+* F) (v s : F) :
    ¬ (X - C s) ^ 3 ∣ test (d.map i) n v

variable {d : R[X]} {n : ℕ}

lemma eval_zero_map (i : R →+* S) (d : R[X]) :
    (d.map i).eval 0 = i (d.eval 0) :=
  (map_zero i ▸ eval_map_apply i 0)

lemma test_map (i : R →+* S) (d : R[X]) (n : ℕ) (v : R) :
    (test d n v).map i = test (d.map i) n (i v) := by
  simp [test, Polynomial.map_comp]

lemma Tame.map (h : Tame d n) (i : R →+* S) : Tame (d.map i) n where
  bound := natDegree_map_le.trans_lt h.bound
  char := by rw [← map_natCast i]; exact h.char.map _
  start := by rw [eval_zero_map]; exact h.start.map _
  simple j := by rw [map_map]; exact h.simple _

lemma Tame.pos (h : Tame d n) : 0 < n := Nat.zero_le _ |>.trans_lt h.bound

private lemma degree [Nontrivial R] (h : Tame d n) (v : R) :
    (d.comp (C v * X)).degree < (X ^ n : R[X]).degree := by
  rw [degree_X_pow]
  apply lt_of_le_of_lt degree_le_natDegree
  norm_cast
  refine natDegree_comp_le.trans_lt (lt_of_le_of_lt ?_ h.bound)
  have e : (C v * X).natDegree ≤ 1 := by
    refine natDegree_mul_le.trans ?_
    simp
  exact (Nat.mul_le_mul_left _ e).trans (Nat.mul_one _).le

lemma Tame.monic [Nontrivial R] (h : Tame d n) (v : R) :
    (test d n v).Monic :=
  (monic_X_pow n).sub_of_left (degree h v)

lemma Tame.natDegree [Nontrivial R] (h : Tame d n) (v : R) :
    (test d n v).natDegree = n := by
  rw [Polynomial.natDegree, test, degree_sub_eq_left_of_degree_lt (degree h v), degree_X_pow]
  simp

lemma test_eval (d : R[X]) (n : ℕ) (v s : R) :
    (test d n v).eval s = 0 ↔ s ^ n = d.eval (v * s) := by
  simp [test, sub_eq_zero]

private lemma unit (hd : IsUnit (d.eval 0)) (hn : 0 < n)
    {v s : R} (h : (test d n v).eval s = 0) : IsUnit s := by
  refine isUnit_of_dvd_unit ?_ hd
  have e := congrArg (eval (v*s)) (divX_mul_X_add d)
  rw [eval_add, eval_mul, eval_X, eval_C, ← (test_eval _ _ _ _).mp h] at e
  rw [← coeff_zero_eq_eval_zero, show coeff d 0 = _ from (eq_sub_of_add_eq' e)]
  exact dvd_sub (dvd_pow_self _ hn.ne') (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)

private lemma start_derivative (hn : IsUnit (n : R)) (hd : IsUnit (d.eval 0)) (hp : 0 < n)
    {s : R} (e : (test d n 0).eval s = 0) :
    IsUnit ((derivative (test d n 0)).eval s) := by
  have hu := unit hd hp e
  rw [test, map_sub, derivative_comp, map_zero, zero_mul, map_zero, zero_mul, sub_zero,
    derivative_X_pow, eval_mul, eval_pow, eval_X]
  exact IsUnit.mul (by simpa) (hu.pow _)

lemma Tame.unit (h : Tame d n) {v s : R} (e : (test d n v).eval s = 0) :
    IsUnit s := Reroute.unit h.start h.pos e

lemma Tame.start_derivative (h : Tame d n) {s : R} (e : (test d n 0).eval s = 0) :
    IsUnit ((derivative (test d n 0)).eval s) :=
  Reroute.start_derivative h.char h.start h.pos e

private def euler (d : R[X]) := X * derivative d

private def wr (d : R[X]) := derivative (euler d) * d - euler d * derivative d

private lemma equation (d : R[X]) (n : ℕ) (v : R) :
    (euler d - C (n : R) * d).comp (C v * X) =
      C (n : R) * test d n v - X * derivative (test d n v) := by
  rw [test, map_sub, derivative_X_pow, derivative_comp, derivative_C_mul,
    derivative_X, mul_one, euler, sub_comp, mul_comp, mul_comp, C_comp, X_comp]
  cases n with
  | zero => simp; ring
  | succ n =>
    rw [pow_succ, Nat.add_sub_cancel]
    ring

private lemma wr_ne [IsDomain R] (hd : d.eval 0 ≠ 0)
    (hd' : (derivative d).eval 0 ≠ 0) :
    wr d ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  simp [wr, euler, hd, hd', derivative_mul] at this

private lemma crit {F : Type} [Field F] {d : F[X]} (hd : IsUnit (d.eval 0))
    (hn : IsUnit (n : F)) (hp : 0 < n) {v s : F}
    (h : (X - C s) ^ 3 ∣ test d n v) :
    ∃ r, (wr d).eval r = 0 ∧ d.eval r ≠ 0 ∧ (euler d).eval r = n * d.eval r := by
  have h' : (X - C s) ^ 2 ∣ derivative (test d n v) := pow_sub_one_dvd_derivative_of_pow_dvd h
  have he : (test d n v).eval s = 0 := dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans h)
  have hv : v ≠ 0 := by
    rintro rfl
    exact (start_derivative hn hd hp he).ne_zero
      (dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h'))
  have p : (X - C s) ^ 2 ∣ (euler d - C (n : F) * d).comp (C v * X) := by
    rw [equation]
    exact dvd_sub (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans h) _)
      (dvd_mul_of_dvd_right h' _)
  have a := dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans p)
  have p' := pow_sub_one_dvd_derivative_of_pow_dvd p
  rw [show 2-1 = 1 from rfl, pow_one, dvd_iff_isRoot] at p'
  rw [IsRoot, eval_comp, eval_mul, eval_C, eval_X, eval_sub, eval_mul, eval_C, sub_eq_zero] at a
  rw [derivative_comp, derivative_C_mul, derivative_X, mul_one, map_sub,
    derivative_C_mul, IsRoot, eval_mul, eval_C, mul_eq_zero_iff_left hv,
    eval_comp, eval_mul, eval_C, eval_X, eval_sub, eval_mul, eval_C, sub_eq_zero] at p'
  refine ⟨_, ?_, ?_, a⟩
  · rw [wr, eval_sub, eval_mul, eval_mul, p', a]; ring
  · rw [← (test_eval ..).mp he]; exact pow_ne_zero _ (unit hd hp he).ne_zero

private lemma obstruction [IsDomain R] (A B W : R[X]) (hW : W ≠ 0) :
    ∃ g : R[X], g ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra R F] (r y : F), aeval r W = 0 →
        aeval r B ≠ 0 → aeval r B * y = aeval r A → aeval y g = 0 := by
  by_contra! h
  let I := {g : R[X] // g ≠ 0}
  choose F inst alg r y h₁ h₂ h₃ bad using fun i : I => h i.val i.property
  have ev (p : R[X]) (z : ∀ i, F i) (i : I) : (aeval z p) i = aeval (z i) p :=
    (aeval_algHom_apply (Pi.evalAlgHom R F i) z p).symm
  have hr : IsAlgebraic R r := ⟨W, hW, funext fun i => (ev ..).trans (h₁ i)⟩
  have ha (p : R[X]) : IsAlgebraic R (aeval r p) :=
    Algebra.isAlgebraic_adjoin_singleton_iff.mpr hr _
      (by rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩)
  have hu : IsUnit (aeval r B) := by
    refine .of_mul_eq_one (fun i => (aeval (r i) B)⁻¹) (funext fun i => ?_)
    rw [Pi.mul_apply, ev, mul_inv_cancel₀ (h₂ i)]; rfl
  have he : aeval r B * y = aeval r A := by
    funext i; rw [Pi.mul_apply, ev, ev, h₃]
  obtain ⟨g, hg, eg⟩ : IsAlgebraic R y :=
    .of_mul hu.mem_nonZeroDivisors (ha B) (by rw [he]; exact ha _)
  apply bad ⟨g, hg⟩
  rw [← ev]
  exact congrFun eg _

lemma exists_tame [IsDomain R] [CharZero R] {p : R[X]} (h : p.eval 0 ≠ 0) :
    ∃ (d : R[X]) (n : ℕ) (m : R), p ∣ d ∧ m ≠ 0 ∧
      ∀ {S : Type} [CommRing S] (i : R →+* S), IsUnit (i m) → Tame (d.map i) n := by
  obtain ⟨d, hp, hd, hd'⟩ : ∃ d, p ∣ d ∧ d.eval 0 ≠ 0 ∧ (derivative d).eval 0 ≠ 0 := by
    by_cases hz : (derivative p).eval 0 = 0
    · refine ⟨p * (X + 1), dvd_mul_right _ _, ?_, ?_⟩ <;> simp [derivative_mul, hz, h]
    · exact ⟨p, dvd_refl _, h, hz⟩
  obtain ⟨g, hg, ann⟩ := obstruction (euler d) d _ (wr_ne hd hd')
  obtain ⟨n, hb, hn⟩ : ∃ n, d.natDegree < n ∧ g.eval (n:R) ≠ 0 := by
    obtain ⟨m, hm⟩ := ((_root_.Polynomial.finite_setOfPred_isRoot hg).preimage
      (Nat.cast_injective (R := R)).injOn).bddAbove
    obtain ⟨n, hn⟩ := exists_gt (max d.natDegree m)
    exact ⟨n, (max_lt_iff.mp hn).1, fun he => (max_lt_iff.mp hn).2.not_ge (hm he)⟩
  have pos := (Nat.zero_le _).trans_lt hb
  refine ⟨d, n, g.eval (n:R) * (d.eval 0 * n), hp,
    mul_ne_zero hn (mul_ne_zero hd (Nat.cast_ne_zero.mpr pos.ne')), ?_⟩
  intro S _ i hi
  rw [map_mul, map_mul, map_natCast, ← eval_zero_map, IsUnit.mul_iff, IsUnit.mul_iff] at hi
  refine ⟨natDegree_map_le.trans_lt hb, hi.2.2, hi.2.1, ?_⟩
  intro F _ j v s hs
  rw [Polynomial.map_map] at hs
  let f := j.comp i
  have hf : IsUnit ((d.map f).eval 0) := by
    rw [← Polynomial.map_map, eval_zero_map]
    exact hi.2.1.map _
  obtain ⟨r, e, hne, hc⟩ := crit hf (by rw [← map_natCast j]; exact hi.2.2.map _) pos hs
  have em : (euler d).map f = euler (d.map f) := by simp [euler, derivative_map]
  have wm : (wr d).map f = wr (d.map f) := by simp [wr, ← derivative_map, em]
  apply (hi.1.map j).ne_zero
  change f _ = 0
  rw [← eval_map_apply, map_natCast, eval_map]
  let := f.toAlgebra
  have ev (p) : aeval r p = (p.map f).eval r := (eval_map f r).symm
  apply ann F r
  · rwa [ev, wm]
  · rwa [ev]
  · rw [ev, ev, em, mul_comm, ← hc]

private lemma cube {F : Type} [CommRing F] [IsDomain R]
    (p : R[X]) (i : R →+* F) {x y z : R}
    (hx : p.eval x = 0) (hy : p.eval y = 0) (hz : p.eval z = 0)
    (h₁ : y ≠ x) (h₂ : z ≠ x) (h₃ : z ≠ y)
    (ey : i y = i x) (ez : i z = i x) :
    (X - C (i x)) ^ 3 ∣ p.map i := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hx
  rw [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero_iff_left (sub_ne_zero.mpr h₁)] at hy
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hy
  rw [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero_iff_left (sub_ne_zero.mpr h₂),
      eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero_iff_left (sub_ne_zero.mpr h₃)] at hz
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hz
  refine ⟨q.map i, ?_⟩
  simp [ey, ez, pow_succ, mul_assoc]

lemma Tame.pair [IsDomain R] (h : Tame d n)
    {F : Type} [Field F] (i : R →+* F) (v : R) {x y z : R}
    (hx : (test d n v).eval x = 0)
    (hy : (test d n v).eval y = 0)
    (hz : (test d n v).eval z = 0)
    (ey : i y = i x) (ez : i z = i x) :
    y = x ∨ z = x ∨ z = y := by
  by_contra! bad
  have := cube _ i hx hy hz bad.1 bad.2.1 bad.2.2 ey ez
  rw [test_map] at this
  exact h.simple _ _ _ this

lemma unique (p : R[X]) (i : R →+* S) [IsLocalHom i] {x y : R}
    (hx : p.eval x = 0) (hy : p.eval y = 0)
    (e : i y = i x) (h : IsUnit ((derivative p).eval x)) :
    y = x := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hx
  have hu : IsUnit (q.eval x) := by simpa [derivative_mul] using h
  have hyu : IsUnit (q.eval y) := by
    apply isUnit_of_map_unit i _
    rw [← eval_map_apply, e, eval_map_apply]
    exact hu.map _
  rw [eval_mul, eval_sub, eval_X, eval_C] at hy
  exact sub_eq_zero.mp (hyu.mul_right_cancel (hy.trans (zero_mul _).symm))

end Reroute
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
