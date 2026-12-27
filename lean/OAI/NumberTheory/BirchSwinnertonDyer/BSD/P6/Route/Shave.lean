module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Cheb
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.ComputeDegree

/-!
# Shaving the delay interval

We have decay in a cost computed on PM witnesses with delay interval
`[0,b]`, and tameness on `[a,b]`, with `a` positive. Thus we have the
same decay with positive delay: combine witnesses using a polynomial
self-map of `[0,b]` approximating the identity on `[a,b]` with image in
`[a/2,b]`.

For the polynomial we use an iterated smooth-step `x ↦ (3x−x³)/2`
on `[-1,1]`; the defect `1−x²` at least squares at every iteration.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
open CategoryTheory BSD.Bound BSD.P3.Vol Polynomial

private def amp (p : ℝ[X]) : ℝ[X] :=
  C ((2:ℝ)⁻¹) * (3*p - p^3)


private lemma amp_degree (p : ℝ[X]) :
    (amp p).natDegree ≤ 4 * p.natDegree := by
  unfold amp
  compute_degree!

  omega

private lemma amp_iter_degree (n : ℕ) (p : ℝ[X]) :
    (amp^[n] p).natDegree ≤ (2^n)^2 * p.natDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    refine (amp_degree _).trans ((Nat.mul_le_mul_left _ ih).trans ?_)
    exact le_of_eq (by ring)

private lemma amp_iter (n : ℕ) (p : ℝ[X]) (x : ℝ) (hs : (p.eval x)^2 ≤ 1) :
    (0 ≤ p.eval x → 0 ≤ (amp^[n] p).eval x) ∧
    (p.eval x ≤ 0 → (amp^[n] p).eval x ≤ 0) ∧
    ((amp^[n] p).eval x)^2 ≤ 1 ∧
    1 - ((amp^[n] p).eval x)^2 ≤ Real.exp (-(p.eval x)^2 * 2^n) := by
  induction n with
  | zero =>
    refine ⟨id,id,hs,?_⟩
    simpa [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-(p.eval x)^2)
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ _ n, ← mul_assoc, mul_two, Real.exp_add, ←sq]
    obtain ⟨hpos,hneg,h1,h2⟩ := ih
    set y := (amp^[n] p).eval x
    rw [show (amp (amp^[n] p)).eval x = y * ((3 - y^2) / 2) by simp [amp,y]; ring]
    have hy : 0 ≤ (3 - y^2) / 2 := by linarith
    refine ⟨fun h => mul_nonneg (hpos h) hy,
      fun h => mul_nonpos_of_nonpos_of_nonneg (hneg h) hy, ?_, ?_⟩
    · linarith [mul_nonneg (sq_nonneg (1-y^2)) (show 0 ≤ 1 - y^2/4 by linarith)]
    · refine le_trans ?_ (pow_le_pow_left₀ (sub_nonneg.mpr h1) h2 2)
      linarith [sq_nonneg (y*(1-y^2))]

variable {a b : ℝ}

private lemma retraction (ha : 0 < a) (hb : a ≤ b) {d : ℝ} (hd : 0 ≤ d) :
    ∃ r : ℝ[X], (r.natDegree : ℝ) ≤ 1 + (2 * (d / (a/2/b)^2 + 1))^2 ∧
    (∀ x ∈ Set.Icc 0 b, r.eval x ∈ Set.Icc (a/2) b) ∧
    (∀ x ∈ Set.Icc a b, |r.eval x - x| ≤ b * Real.exp (-d)) := by
  have bpos := ha.trans_le hb
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near
    (show 1 ≤ d / (a/2/b)^2 + 1 from le_add_of_nonneg_left (by positivity))
    (show (1:ℝ) < 2 by norm_num)
  let p : ℝ[X] := (X - C (a/2)) * C b⁻¹
  let q := amp^[n+1] p
  let r := X + (C b - X) * ((1 - q) * C ((2:ℝ)⁻¹))
  have ep x : p.eval x = (x - a/2)/b := by simp [p, div_eq_mul_inv]
  have er x : r.eval x = x + (b-x) * ((1 - q.eval x)/2) := by simp [r,div_eq_mul_inv]
  have small {x} (hx : 0 ≤ x) (hxb : x ≤ b) : (p.eval x)^2 ≤ 1 := by
    have : |p.eval x| ≤ 1 := by
      rw [ep, abs_div, abs_of_pos bpos, div_le_one bpos, abs_le]
      constructor <;> linarith
    simpa using pow_le_pow_left₀ (abs_nonneg _) this 2
  refine ⟨r, ?_, ?_, ?_⟩
  · have gp : p.natDegree ≤ 1 := by unfold p; compute_degree!
    have gq : q.natDegree ≤ (2 * 2^n)^2 := by
      simpa only [mul_one,pow_succ' _ n] using
        (amp_iter_degree (n+1) p).trans (Nat.mul_le_mul_left _ gp)
    have gr : r.natDegree ≤ 1 + q.natDegree := by unfold r; compute_degree!
    refine le_trans (by exact_mod_cast gr.trans (Nat.add_le_add_left gq 1) :
        (r.natDegree:ℝ) ≤ 1 + (2 * 2^n)^2) ?_
    gcongr
  · rintro x ⟨hx,hxb⟩
    obtain ⟨_,hneg,hq,_⟩ := amp_iter (n+1) p x (small hx hxb)
    change (q.eval x)^2 ≤ 1 at hq
    rw [er]
    have hh : (1 - q.eval x)/2 ∈ Set.Icc (0:ℝ) 1 := by
      constructor <;> nlinarith only [hq]
    refine ⟨?_, by nlinarith only [hxb, hh.2]⟩
    by_cases h : x ≤ a/2
    · have : q.eval x ≤ 0 := hneg (by rw [ep]; exact
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) bpos.le)
      nlinarith only [hxb, this, hx, hb]
    · nlinarith only [h, hxb, hh.1]
  · rintro x ⟨hax,hxb⟩
    have hx := ha.le.trans hax
    obtain ⟨hpos,_,hq,eq⟩ := amp_iter (n+1) p x (small hx hxb)
    change (q.eval x)^2 ≤ 1 at hq
    have hx' : a/2/b ≤ p.eval x :=
      (div_le_div_of_nonneg_right (show a/2 ≤ x-a/2 by linarith) bpos.le).trans_eq (ep x).symm
    have hq₁ : q.eval x ≤ 1 := by nlinarith only [hq]
    have hq₀ : 0 ≤ q.eval x := hpos (le_trans (by positivity) hx')
    rw [er, add_sub_cancel_left, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hxb)
      (by linarith only [hq₁]))]
    refine mul_le_mul (sub_le_self _ hx) ?_ (by linarith only [hq₁]) bpos.le
    refine (show (1 - q.eval x)/2 ≤ 1 - (q.eval x)^2 by
      nlinarith only [hq₁,hq₀]).trans (eq.trans (Real.exp_le_exp.mpr ?_))
    rw [neg_mul,neg_le_neg_iff,mul_comm]
    have : d / (a/2/b)^2 ≤ 2^(n+1) := by linarith only [hu]
    rw [div_le_iff₀ (by positivity)] at this
    exact this.trans (by gcongr)

private lemma approx (ha : 0 < a) (hb : a ≤ b) {d : ℝ} {r : ℝ[X]}
    (ok : ∀ x ∈ Set.Icc 0 b, r.eval x ∈ Set.Icc (a/2) b)
    (near : ∀ x ∈ Set.Icc a b, |r.eval x - x| ≤ b * Real.exp (-d))
    {p : ℝ[X]} (hp : IsTest (a/2) b p) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    |(p.comp r - p).eval x| ≤ 8 * ((p.natDegree:ℝ)+1)^3 * Real.exp (-d) := by
  have bpos := ha.trans_le hb
  have ab : a/2 < b := by linarith
  have hv := (convex_Icc (a/2) b).norm_image_sub_le_of_norm_deriv_le
    (fun _ _ => p.differentiableAt)
    (fun t ht => by simpa [Polynomial.deriv] using hp.derivative ab t ht)
    (show x ∈ Set.Icc (a/2) b from ⟨le_trans (by linarith) hx.1,hx.2⟩)
    (ok x ⟨ha.le.trans hx.1,hx.2⟩)
  rw [eval_sub,eval_comp]
  refine hv.trans ((mul_le_mul_of_nonneg_left (near x hx)
    (by have := sub_pos.mpr ab; positivity)).trans ?_)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
  nlinarith only [hb,show 0 ≤ ((p.natDegree:ℝ)+1)^3 by positivity]


variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

/-- Combine the better weight and the better delay interval, up to
halving the latter's left endpoint. -/
public lemma shave (ha : 0 < a) (hb : a ≤ b)
    {I : Type*} {f : I → Series W W} {u d : I → ℝ}
    (wide : PMWeight u (fun _ => 0) (fun _ => b) (fun i => -d i) f)
    (sharp : PMWeight u (fun _ => a) (fun _ => b) (fun _ => 0) f)
    (hd : ∀ i, 0 ≤ d i) (mod : Moderate u d) :
    PMWeight u (fun _ => a/2) (fun _ => b) (fun i => -d i) f := by
  apply PMWeight.of_test
  intro J v g hu p ok pc
  choose r deg range near using fun j => retraction ha hb (hd (g j))
  have rd : Moderate v (fun j => (r j).natDegree) := by
    have lim : Moderate v (fun j => 1 + (2 * (d (g j) / (a/2/b)^2 + 1))^2) := by
      simp only [div_eq_mul_inv]
      growth_bound
    exact lim.of_le' (fun j => by simpa using deg j)
  let q (j : J) := (p j).comp (r j)
  have qc : Moderate v (fun j => (q j).natDegree) :=
    (pc.mul rd).of_le' (fun j => by
      rw [Nat.abs_cast,←Nat.cast_mul,Nat.cast_le]; exact natDegree_comp_le)

  have qw : Weight v (fun j => -d (g j)) (fun j => moment (f (g j)) (q j)) :=
    ((wide.reindex g).mono hu).test
      (fun j x hx => by dsimp [q]; rw [eval_comp]; exact ok j _ (range j _ hx)) qc
  let e j : ℝ := 8 * ((p j).natDegree+1 : ℝ)^3
  have he : Moderate v e := by unfold e; growth_bound
  have diff : Weight v (fun j => -d (g j)) (fun j => moment (f (g j)) (q j - p j)) := by
    refine (((sharp.reindex g).mono hu).test_bound (v := fun j => ell (e j) + -d (g j)) ?_ ?_
      ).of_le_add he.ell (fun _ => (add_zero _).trans_le (add_comm ..).le)
    · intro j x hx
      rw [Real.exp_add,exp_ell]
      exact (approx ha hb (range j) (near j) (ok j) x hx).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self (e j)).trans (le_add_of_nonneg_left zero_le_one))
          (Real.exp_pos _).le)
    · refine (qc.add pc).of_le' (fun j => ?_)
      rw [Nat.abs_cast,←Nat.cast_add,Nat.cast_le]
      exact (natDegree_sub_le _ _).trans (by omega)
  exact (qw.sub diff).congr (fun _ => by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
