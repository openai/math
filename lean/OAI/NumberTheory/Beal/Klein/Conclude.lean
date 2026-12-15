module

public import OAI.NumberTheory.Beal.Klein.Box
public import OAI.NumberTheory.Beal.Klein.Certificate
import OAI.NumberTheory.Beal.Klein.Map
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Soundness of elimination certificates

Given a solution realizing a candidate, we get a realization of the chart by a
matrix `X`. Thus we can identify the meaning of all the `test` calls (see
`Realizes.test_iff`). After that:

* Good-prime certificates: apply the good prime criterion at `X z`.
* Triple certificates: the columns specified by the certificate, namely `X P / r`,
  are in Gamma. We know their volume and can verify p-blocking. Thus:
  * obstruction: contradict p-divisibility of the volume;
  * box: reduce to the box search via `Box.exclude`, having also checked the
    quartic tensor.

This is combined in `conclude`, ruling out solutions given the established theories,
sieve goals and verification.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Klein.Elimination
set_option autoImplicit false

open Phys

/-! ### Number checks -/

private lemma prime_ok {p : ℕ} (h : prime p = true) : p.Prime := by
  simp only [prime, decide_eq_true_eq] at h
  generalize min (p-1) 400 = k at h
  obtain ⟨hp, bound, cop⟩ := h
  have lt := (Nat.coprime_factorial_iff (by omega)).mp cop
  by_contra bad
  exact (Nat.minFac_sq_le_self (by omega) bad).not_gt
    (bound.trans_le (Nat.pow_le_pow_left lt _))

private def re (x : Diff) : ℝ := x.val

private lemma isMap : IsMap re := by
  constructor <;> simp [re, Diff.val_add, Diff.val_mul, Diff.val_neg, Diff.val_pow,
    Diff.val_zero, Diff.val_one, Diff.val_sub, Diff.val_natCast]

private lemma re_intCast (x : ℤ) : re x = x := by simp [re, Diff.val_intCast]

private lemma re_one_ne : re 1 ≠ 0 := by rw [isMap.one]; exact one_ne_zero

private lemma equal_iff (a b : Diff) : a.equal b = true ↔ re a = re b := by
  simp [re, Diff.equal_iff]

private lemma nonzero_iff (a : Diff) : nonzero a = true ↔ re a ≠ 0 := by
  simp only [nonzero, Bool.not_eq_true', ← Bool.not_eq_true, equal_iff, isMap.zero]

private lemma formEq_iff (A B : Form Diff) : formEq A B = true ↔ A.map re = B.map re := by
  simp [formEq, equal_iff, Form.map, and_assoc]

private lemma divides_iff {a b : Diff} {x : ℝ} (ha : re a ≠ 0) (eq : re b = re a * x) :
    divides a b = true ↔ IsZ x := by
  rw [divides, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero, a.mag_eq, b.mag_eq,
      Int.natAbs_dvd_natAbs]
  unfold re at *
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, mul_left_cancel₀ ha ?_⟩
    rw [← eq, hz, Int.cast_mul]
  · rintro ⟨z, rfl⟩
    exact ⟨z, by exact_mod_cast eq⟩

/-! ### Realize the selected chart -/

variable {L X : Mat ℝ} {c : Chart}

private structure Realizes (L X : Mat ℝ) (c : Chart) : Prop where
  nz : re c.d ≠ 0
  vol : X.vol = re c.d
  model : Model X 1 (c.A.map re)
  rat : X.Cols (InQ L)

private lemma realizes_select [PhysicalTheory]
    {A : Form ℤ} {v : Vec ℝ}
    (vol : L.vol = 1) (m : Model L 1 A.cast) (hv : InL L v)
    {a : InvData Diff} (ha : a.map re = invs v)
    (nz : nonzero (select a).d = true) :
    ∃ X, Realizes L X (select a) := by
  obtain ⟨hk, hw, hl⟩ := PhysicalTheory.frameQ vol m hv
  rw [nonzero_iff] at nz
  revert nz
  unfold select
  rw [mainForm_eq]
  have hj : re a.j = j v := congrArg InvData.j ha
  simp only [Bool.cond_eq_ite]
  split
  · intro nz
    refine ⟨mainBasis v 1 0, nz, ?_, ?_, hv.inQ, hk, ?_⟩
    · simp [PhysicalTheory.mainVol, isMap.m, ha]
    · simp only [isMap.mainForm, isMap.one, isMap.zero, ha]
      exact PhysicalTheory.mainModel ..
    · simpa [mainBasis] using hw
  split
  · intro nz
    refine ⟨mainBasis v 0 1, nz, ?_, ?_, hv.inQ, hk, ?_⟩
    · simp [PhysicalTheory.mainVol, hj]
    · simp only [isMap.mainForm, isMap.one, isMap.zero, ha]
      exact PhysicalTheory.mainModel ..
    · simpa [mainBasis] using hl
  · intro nz
    refine ⟨sideBasis v, nz, ?_, ?_, hv.inQ, hw, hl⟩
    · simp [PhysicalTheory.sideVol, isMap.n, ha]
    · simp only [isMap.sideForm, ha]
      exact PhysicalTheory.sideModel ..

/-! ### Test on vectors -/

private def point (X : Mat ℝ) (z : Vec Diff) (r : Diff) :=
  (X.mulVec (z.map re)).scale (re r)⁻¹

namespace Realizes

variable (R : Realizes L X c)
include R

private lemma point_rat (z : Vec Diff) {r : Diff} (hr : re r ≠ 0) :
    InQ L (point X z r) :=
  (InQ.mulVec R.rat (z.map Diff.val)).scale_inv (n := r.val) (by simpa [re] using hr)

variable [PhysicalTheory]

private lemma test_iff (z : Vec Diff) {r s : Diff} (hr : re r ≠ 0) (hs : re s ≠ 0) :
    let v := point X z r
    test c z r s = true ↔
    IsZ (K v / re s) ∧ IsZ (h v / re s) ∧ IsZ (T v / re s) := by
  intro v
  have hd := R.nz
  have hx : X.vol ≠ 0 := by rwa [R.vol]
  have eq : X.mulVec (z.map re) = v.scale (re r) := by
    simp [v, point, Vec.scale_scale, hr]
  have e := PhysicalTheory.eval hx R.model (z.map re)
  rw [R.vol, eq] at e
  have hom := PhysicalTheory.hom (re r) v
  simp only [invs, InvData.mk.injEq] at hom
  rw [hom.1, hom.2.1, hom.2.2.1] at e
  obtain ⟨Q, H, T'⟩ := e
  rw [test_eq]
  simp only [testSpec, Bool.and_eq_true, and_assoc]
  refine and_congr (divides_iff ?_ ?_) (and_congr (divides_iff ?_ ?_) (divides_iff ?_ ?_))
  all_goals
    simp only [isMap.neg, isMap.mul, isMap.pow, isMap.ofNat, isMap.q, isMap.h,
      isMap.t9, Q, H, T', q, t, mul_assoc _ (re s), mul_div_cancel₀ _ hs]
    first | positivity | ring

private lemma test_one (z : Vec Diff) {r : Diff} (hr : re r ≠ 0) :
    test c z r 1 = true ↔ Test (point X z r) := by
  simpa [isMap.one, Test] using R.test_iff z hr re_one_ne

/-! ### Good-prime step -/

private lemma no_good [GeometryTheory] (ready : Ready L)
    {p : ℕ} {z : Vec Diff} (h : good c p z = true) : False := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true] at h
  obtain ⟨⟨⟨hp, hp5, hp7⟩, t₁⟩, t₂⟩ := h
  have pn : re p ≠ 0 := by rw [isMap.natCast]; positivity
  have h₁ := (R.test_iff z re_one_ne pn).mp t₁
  rw [isMap.natCast] at h₁
  have h₂ := GeometryTheory.good (prime_ok hp) hp5 hp7 ready (R.point_rat z re_one_ne) h₁
  refine t₂ ((R.test_one z pn).mpr ?_)
  simpa [point, isMap.one, isMap.natCast] using h₂

/-! ### Triple steps -/

private def matrix (X : Mat ℝ) (T : Triple) :=
  (X * T.P.map re).scale (re T.r)⁻¹

variable {T : Triple}

omit R [PhysicalTheory] in
private lemma relation (hr : re T.r ≠ 0) :
    X * T.P.map re = (matrix X T).scale (re T.r) := by
  rw [matrix, Mat.scale_scale, mul_inv_cancel₀ hr, Mat.one_scale]

private lemma of_basis {n d : Diff} (h : basis c T n d = true) :
    re T.r ≠ 0 ∧
    (matrix X T).Cols (Gamma L) ∧
    (matrix X T).vol * re d = re n := by
  simp only [basis, Bool.and_eq_true, nonzero_iff, equal_iff] at h
  obtain ⟨⟨⟨⟨hr, eq⟩, a⟩, b⟩, c'⟩ := h
  refine ⟨hr, ?_, ?_⟩
  · have aux (z : Vec Diff) (hz : test c z T.r 1 = true) : Gamma L (point X z T.r) :=
      ⟨R.point_rat z hr, (R.test_one z hr).mp hz⟩
    exact ⟨aux _ a, aux _ b, aux _ c'⟩
  · simp only [isMap.mul, isMap.pow, isMap.det, ← R.vol] at eq
    rw [← Mat.vol_mul, relation hr, Mat.vol_scale, mul_assoc] at eq
    exact mul_left_cancel₀ (pow_ne_zero _ hr) eq

private lemma of_blocked (hr : re T.r ≠ 0) {p : ℕ} (hp : p ≠ 0)
    (h : blocked c T p = true) : Blocked (matrix X T) p := by
  intro x y z hx hy hz test_pt
  simp only [blocked, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, and_assoc, Bool.not_eq_true', ← Bool.not_eq_true] at h
  rcases h x hx y hy z hz with h0 | fail
  · exact h0
  · exfalso
    have hn : re (T.r * p) ≠ 0 := by
      rw [isMap.mul, isMap.natCast]
      exact mul_ne_zero hr (by exact_mod_cast hp)
    apply fail
    apply (R.test_one _ hn).mpr
    rw [point, mulVec_eq, isMap.mulVec, Mat.mulVec_mulVec, isMap.mul]
    simp only [Vec.map, isMap.natCast]
    simpa only [matrix, Mat.scale_mulVec, Vec.scale_scale, mul_inv_rev] using test_pt

private lemma no_obstruction [GeometryTheory] (ready : Ready L)
    {p : ℕ} {n d : ℤ} (h : obstruction c T p n d = true) : False := by
  simp only [obstruction, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hn, pn, pd⟩, test_B⟩, block⟩ := h
  obtain ⟨hr, cols, vol⟩ := R.of_basis test_B
  rw [re_intCast, re_intCast] at vol
  have pp := prime_ok hp
  exact GeometryTheory.obstruction ready cols pp (R.of_blocked hr pp.ne_zero block)
    vol hn pn pd

private lemma no_box [GeometryTheory] (search : BoxGoal) (ready : Ready L)
    {s : Solution} (lifted : Lifted s L.a)
    {b : Box} (hb : b ∈ boxes) (h : box c T b = true) : False := by
  simp only [box, Bool.and_eq_true, formEq_iff] at h
  obtain ⟨⟨⟨test_B, b₂⟩, b₃⟩, form⟩ := h
  obtain ⟨hr, cols, vol⟩ := R.of_basis test_B
  rw [re_intCast, isMap.one] at vol
  apply Box.exclude search ready lifted hb cols
    (R.of_blocked hr (by decide) b₂) (R.of_blocked hr (by decide) b₃) vol
  apply PhysicalTheory.changeModel hr (relation hr) R.model
  have eq : b.A.cast.map re = b.A.cast := by simp [Form.cast, Form.map, re_intCast]
  simpa only [pull_eq, isMap.form_scale, isMap.pull, isMap.pow, eq, re_intCast] using form

private lemma eliminate [GeometryTheory] (search : BoxGoal) (ready : Ready L)
    {s : Solution} (lifted : Lifted s L.a)
    {cert : Cert} (h : method c cert = true) : False := by
  cases cert with
  | good => exact R.no_good ready h
  | obstruction => exact R.no_obstruction ready h
  | box =>
    rw [method, Option.any_eq_true] at h
    obtain ⟨b, hb, h⟩ := h
    exact R.no_box search ready lifted (List.mem_of_getElem? hb) h

end Realizes

/-- Close the argument given theory, sieves and verification. -/
public theorem conclude [PhysicalTheory] [GeometryTheory]
    (search : BoxGoal) (candidate : CandidateGoal) (done : Verified)
    (s : Solution) : False := by
  obtain ⟨L', A, v, a, ready, lifted, model, hv, mem, eq⟩ := candidate s
  obtain ⟨cert, check⟩ := done a mem
  simp only [verify, Bool.and_eq_true] at check
  have ha : a.cast.map re = invs v := by
    simp [eq, InvData.cast, InvData.map, re_intCast]
  obtain ⟨_, R⟩ := realizes_select ready.vol model hv ha check.1
  exact R.eliminate search ready lifted check.2

end OAI.NumberTheory.Beal.Klein.Elimination
