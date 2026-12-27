module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Dup.HeightBound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Three89.Three89
import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Odd
import Mathlib.NumberTheory.Padics.RingHoms


set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Dup

open BSDSpec.Three89
open WeierstrassCurve WeierstrassCurve.Affine Filter Height Real Topology

variable {C : WeierstrassCurve ℚ}

structure HeightOK (h : C.toAffine.Point → ℝ) : Prop where
  dbl (T) : h (T+T) = 4*h T
  lim (T) : Tendsto (fun n : ℕ => logHeight ((2^n : ℕ) • T).xRep / 4^n)
    atTop (𝓝 (h T))

private def bot (x : ℝ) (n : ℕ) :=
  (n * 0.693147 + 1 - 2^n / x^2)/2

private def top (x : ℝ) (n : ℕ) :=
  n * 0.693148 + x / 2^n - 1

private lemma lower_cert {x : ℝ} (hx : 0 < x) (n : ℕ) :
    bot x n ≤ log x := by
  have h := log_le_sub_one_of_pos (show 0 < 2^n / x^2 by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
  have h2 : 0.693147 ≤ log 2 := by linarith [log_two_gt_d9]
  unfold bot
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]

private lemma upper_cert {x : ℝ} (hx : 0 < x) (n : ℕ) :
    log x ≤ top x n := by
  have h := log_le_sub_one_of_pos (show 0 < x / 2^n by positivity)
  rw [log_div (by positivity) (by positivity),log_pow] at h
  have h2 : log 2 ≤ 0.693148 := by linarith [log_two_lt_d9]
  unfold top
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]

private lemma cert {x : ℝ} {a b k : ℝ} {A D : ℤ}
    (e : low A D ≤ k*x ∧ k*x ≤ box A D + log 17 / 3)
    (n m : ℕ) (hk : 0 < k) (nz : D ≠ 0)
    (hl : k*a < bot ((A:ℝ)^2 + 4/3*(D:ℝ)^2) n / 2)
    (hu : top (max |(A:ℝ)| |(D:ℝ)|) m + top 17 4 / 3 < k*b) :
    a < x ∧ x < b := by
  constructor
  · apply (mul_lt_mul_iff_right₀ hk).mp
    apply lt_of_lt_of_le hl
    apply le_trans _ e.1
    unfold low
    gcongr
    exact lower_cert (by positivity) n
  · apply (mul_lt_mul_iff_right₀ hk).mp
    apply lt_of_le_of_lt _ hu
    apply le_trans e.2
    unfold box
    gcongr <;> exact upper_cert (by positivity) _

private lemma shapeE : Shape E.toAffine ↑(1:ℤ) := by
  constructor <;> norm_num [E]

private lemma unitE : IsCoprime 389 (1:ℤ) := by rw [Int.isCoprime_iff_gcd_eq_one]; decide

section

variable {h : E.toAffine.Point → ℝ} (ok : HeightOK h)
include ok

private lemma twice {A : ℤ} {T : E.toAffine.Point} (rep : Rep 1 T A 1) :
    let X := m A 1
    let Y := 1 * g A 1
    let Z := m X Y
    let D := Y * g X Y
    low Z D ≤ 16*h T ∧ 16*h T ≤ box Z D + log 17 / 3 := by
  have rr := (rep.dbl shapeE unitE).dbl shapeE unitE
  have e := bounds shapeE unitE rr (ok.lim _)
  rw [ok.dbl,ok.dbl,←mul_assoc] at e
  norm_num only at e
  exact e

private lemma height_zero {T} (rep : Rep 1 T 0 1) :
    0.324 < h T ∧ h T < 0.36 := by
  apply cert (twice ok rep) 30 7 <;> norm_num [bot,top,g,m]

lemma heightP : 0.324 < h P ∧ h P < 0.36 :=
  height_zero ok ⟨by decide,by rw [Int.isCoprime_iff_gcd_eq_one]; decide,_,_,_,rfl,by norm_num⟩

lemma heightQ : 0.468 < h Q ∧ h Q < 0.52 := by
  have rep : Rep 1 Q 1 1 :=
    ⟨by decide,by rw [Int.isCoprime_iff_gcd_eq_one]; decide,_,_,_,rfl,by norm_num⟩
  apply cert (twice ok rep) 43 10 <;> norm_num [bot,top,g,m]

lemma heightSub : 0.677 < h (P-Q) ∧ h (P-Q) < 0.74 := by
  have rep : Rep 1 (P-Q) (-1) 1 := by
    refine ⟨by decide,by rw [Int.isCoprime_iff_gcd_eq_one]; decide,?_⟩
    rw [sub_eq_add_neg,P,Q,Point.neg_some]
    refine ⟨_,_,_,Point.add_of_X_ne (by decide),?_⟩
    rw [slope_of_X_ne (by decide)]
    norm_num [negY,addX,E]
  apply cert (twice ok rep) 63 16 <;> norm_num [bot,top,g,m]

lemma minE (T) (hne : T ≠ 0) : 0.324 < h T := by
  obtain ⟨A,D,pos,rep⟩ := exists_rep shapeE hne
  by_cases ha : A = 0
  · subst A
    have u := rep.cop.symm.isUnit_of_dvd (dvd_zero D)
    have : D = 1 := (Int.isUnit_iff.mp u).resolve_right (by omega)
    subst D
    exact (height_zero ok rep).1
  have h1 : (1:ℝ) ≤ (A:ℝ)^2 := by
    have : 0 < A^2 := by positivity
    exact_mod_cast (show 1 ≤ A^2 from this)
  have h2 : (1:ℝ) ≤ (D:ℝ)^2 := by
    have : 0 < D^2 := by positivity
    exact_mod_cast (show 1 ≤ D^2 from this)
  calc
    _ < log (7/3) / 2 := by
      have := lower_cert (show (0:ℝ) < 7/3 by norm_num) 2
      unfold bot at this
      linarith
    _ ≤ low A D := by unfold low; gcongr; linarith
    _ ≤ _ := (bounds shapeE unitE rep (ok.lim _)).1

end

private lemma shape0 : Shape F0.toAffine ↑(-2:ℤ) := by
  constructor <;> norm_num [F0]

lemma minF0 {h : F0.toAffine.Point → ℝ} (ok : HeightOK h)
    (T) (hne : T ≠ 0) : 0 < h T := by
  obtain ⟨A,D,pos,rep⟩ := exists_rep shape0 hne
  have u : IsCoprime 389 (-2:ℤ) := by rw [Int.isCoprime_iff_gcd_eq_one]; decide
  apply lt_of_lt_of_le _ (bounds shape0 u rep (ok.lim _)).1
  unfold low
  apply div_pos (log_pos _) (by norm_num)
  have : (1:ℝ) ≤ (D:ℝ)^2 := by
    have : 0 < D^2 := by positivity
    exact_mod_cast (show 1 ≤ D^2 from this)
  linarith [sq_nonneg (A:ℝ)]

private lemma shape1 : Shape F1.toAffine ↑(-4:ℤ) := by
  constructor <;> norm_num [F1]

private lemma unit1 : IsCoprime 389 (-4:ℤ) := by rw [Int.isCoprime_iff_gcd_eq_one]; decide

section

variable {h : F1.toAffine.Point → ℝ} (ok : HeightOK h)
include ok

lemma heightR : 2.6 < h R ∧ h R < 3.6 := by
  have rep : Rep (-4) R (-13) 4 :=
    ⟨by decide,by rw [Int.isCoprime_iff_gcd_eq_one]; decide,_,_,_,rfl,by norm_num⟩
  have b := bounds shape1 unit1 rep (ok.lim _)
  rw [←one_mul (h R)] at b
  apply cert b 15 4 <;> norm_num [bot,top]

omit ok in
private lemma unit {x y : ℚ_[2]}
    (e : y^2 = x^3 - 4*x^2 - 32*x - 16) : 1 ≤ ‖x‖ := by
  by_contra! hx
  let z : ℤ_[2] := ⟨x,hx.le⟩
  let r := z^3 - 4*z^2 - 32*z - 16
  have er : y^2 = r := by simpa [r,z]
  have hy : ‖y‖ ≤ 1 := by
    apply (pow_le_one_iff_of_nonneg (norm_nonneg y) two_ne_zero).mp
    rw [← norm_pow, er]
    exact r.2
  let w : ℤ_[2] := ⟨y,hy⟩
  have u : IsUnit z := odd₁ (y := w)
    (by simpa using PadicInt.irreducible_p (p:=2)) (Subtype.ext er)
  exact hx.ne (PadicInt.isUnit_iff.mp u)

omit ok in
private lemma four {T : F1.toAffine.Point} {A D} (rep : Rep (-4) T A D) : 4 ∣ D := by
  obtain ⟨x,y,e,-,r⟩ := rep.eqn
  have h : y^2 = x^3 - 4*x^2 - 32*x - 16 := by
    have g := (equation_iff _ _).mp e.1
    norm_num [F1] at g
    linear_combination g
  have hx : 1 ≤ ‖(x : ℚ_[2])‖ := unit (y := y) (by exact_mod_cast h)
  have eq : (x : ℚ_[2]) * D = ↑((-4)*A) := by exact_mod_cast r
  have l : ‖(D : ℚ_[2])‖ ≤ ‖(↑((-4)*A) : ℚ_[2])‖ := by
    rw [← eq,norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hx

  apply (Padic.norm_int_le_pow_iff_dvd (p:=2) D 2).mp
  exact l.trans ((Padic.norm_int_le_pow_iff_dvd _ _).mpr
    (dvd_mul_of_dvd_left (by decide) _))

lemma minF1 (T) (hne : T ≠ 0) : 0.9 < h T := by
  obtain ⟨A,D,pos,rep⟩ := exists_rep shape1 hne
  calc
    _ < log 4 := by
      rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
      norm_num
      linarith [log_two_gt_d9]
    _ ≤ box A D := by
      have hd : (4:ℝ) ≤ ↑D := by exact_mod_cast Int.le_of_dvd pos (four rep)
      exact log_le_log (by norm_num)
        ((hd.trans (le_abs_self _)).trans (le_max_right _ _))
    _ ≤ low A D := box_le rep.nz
    _ ≤ _ := (bounds shape1 unit1 rep (ok.lim _)).1

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Dup
