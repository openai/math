module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Dyad.Lift


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Point
open Common

abbrev W := BSD.P6.Three89.W (-4)

lemma W_eq : W = ⟨0, -4, 0, -32, -16⟩ := rfl

attribute [local instance_reducible] H

abbrev F := BSD.P6.Three89.F1

abbrev V (K : Type) [Field K] [CharZero K] := (W.map (algebraMap ℚ K)).toAffine

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]

def pt (x y : K) (h : (V K).Equation x y) : F.pts K :=
  Cubic.aff W (algebraMap ℚ K) x y h

lemma eq_iff {x y : K} :
    (V K).Equation x y ↔ y^2 = x^3-4*x^2-32*x-16 := by
  simp [WeierstrassCurve.Affine.equation_iff, V, W_eq, sub_eq_add_neg]

lemma neg_pt {x y u v : K} {h : (V K).Equation x y} {k : (V K).Equation u v}
    (hx : u = x) (hy : v = -y) :
    pt u v k = -(pt x y h) := by
  classical
  change Cubic.ofPt W (algebraMap ℚ K) (.mk k) = -(Cubic.ofPt W _ (.mk h))
  rw [← map_neg]
  congr 1
  unfold WeierstrassCurve.Affine.Point.mk
  rw [WeierstrassCurve.Affine.Point.neg_some]
  simp [WeierstrassCurve.Affine.negY, W_eq, hx, hy]

lemma map_pt (g : K →ₐ[ℚ] L) {x y : K} {u v : L} {h : (V K).Equation x y}
    {k : (V L).Equation u v} (hx : g x = u) (hy : g y = v) :
    F.mapPts g (pt x y h) = pt u v k := by
  subst u v
  exact Cubic.map_aff W g.toRingHom g.comp_algebraMap x y h

lemma map_neg_pt (g : K →ₐ[ℚ] L) {x y : K} {u v : L} {h : (V K).Equation x y}
    {k : (V L).Equation u v} (hx : g x = u) (hy : g y = -v) :
    F.mapPts g (pt x y h) = -pt u v k :=
  (map_pt g (k := eq_iff.mpr (by rw [neg_sq]; exact eq_iff.mp k)) hx hy).trans (neg_pt rfl rfl)

def t (c : Chart K) (i : Five) := c.emb (B ℚ i)

lemma t_next (c : Chart K) (i : Five) : t c (i+1) = (t c i)^2 - 2 := by
  rw [t, t, ← map_pow, ← map_ofNat c.emb 2, ← map_sub]
  congr 1
  exact Subtype.ext (beta_step i)

lemma t_map (c : Chart K) (d : Chart L) (g : K →ₐ[ℚ] L) (i : Five) :
    g (t c (i - c.idx d g)) = t d i := by
  rw [t, t, ← Chart.emb_idx c d]
  exact congrArg d.emb ((orbit.push (c.idx d g) (i-c.idx d g)).trans (by rw [sub_add_cancel]))

lemma t_eq (c : Chart K) (i) : T (t c i) = 0 := by
  have e : T (B ℚ 0) = 0 := Subtype.ext T_beta
  have h := congrArg c.emb (congrArg (orbit.rot i) e)
  simpa [T, t, map_ofNat, orbit.push] using h

def a {R : Type} [CommRing R] (x : R) := -x*(x+2)
def bnum {R : Type} [CommRing R] (x : R) := 6*x^4+16*x^3+2*x^2-18*x-9
def b (x : K) := bnum x / 11

def Quad {R : Type} [CommRing R] (x y : R) :=
  11*y^2+4*x^3+4*x^2-8*x+1 = 0

lemma eq_quad {u x y : K} (hu : u^2 = 11) (h : Quad x y) :
    (V K).Equation (-4*x) (4*u*y) := by
  rw [eq_iff]
  unfold Quad at h
  linear_combination 16*y^2*hu + 16*h

lemma quad (c : Chart K) (i) : Quad (a (t c i)) (b (t c i)) := by
  unfold Quad a b bnum
  have e := t_eq c i
  unfold T at e
  generalize t c i = x at *
  linear_combination 4/11 * (9*x^3 + 39*x^2 + 56*x + 23) * e

open scoped Classical in
def S : Signed F where
  S c i := pt _ _ (eq_quad c.sq (quad c i))
  natural c d g := by
    funext i
    rw [Chart.act_apply]
    split
    · next h =>
      apply map_pt <;>
        simp [a, b, bnum, map_ofNat, h, t_map]
    · next h =>
      have hn := (c.sign d g).resolve_left h
      apply map_neg_pt <;>
        simp [a, b, bnum, map_ofNat, hn, t_map]

lemma S_eq (c : Chart K) (i) :
    S.S c i = pt _ _ (eq_quad c.sq (quad c i)) := rfl

namespace Sign

open WeierstrassCurve.Affine

def x : (V ℝ).Point → ℝ
| .zero => 1
| .some x _ _ => x

lemma nz (P : (V ℝ).Point) : x P ≠ 0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y h =>
    change x ≠ 0
    rintro rfl
    nlinarith [eq_iff.mp h.1]

lemma triple (P Q : (V ℝ).Point) : 0 < x P * x Q * x (P+Q) := by
  cases P with
  | zero =>
    rw [show Point.zero = (0 : (V ℝ).Point) from rfl, zero_add,
      show x 0 = 1 from rfl, one_mul]
    exact mul_self_pos.mpr (nz Q)
  | some a y ha =>
    let P := Point.some a y ha
    have na := mul_self_pos.mpr (nz P)
    cases Q with
    | zero =>
      change 0 < x P * 1 * x (P+0)
      rwa [add_zero, mul_one]
    | some b z hb =>
      by_cases h : a = b ∧ y = (V ℝ).negY b z
      · rw [Point.add_of_Y_eq h.1 h.2]
        obtain ⟨rfl, _⟩ := h
        simpa [x] using na
      rw [Point.add_some h, x, x, x]
      have e := addPolynomial_slope ha.1 hb.1 h
      generalize (V ℝ).slope a b y z = m at e ⊢
      have t := congrArg (Polynomial.eval (0:ℝ)) e
      rw [addPolynomial_eq] at t
      simp [_root_.Cubic.toPoly, -addX, V, W_eq] at t
      apply lt_of_lt_of_eq _ t
      nlinarith [sq_nonneg (y-a*m)]

lemma noDouble (c : Chart ℝ) (i : Five) (ht : 0 < t c i) (hu : t c i < 1)
    (w : F.pts ℝ) : w+w ≠ S.R c i := by
  let e := (Cubic.ofPt W (algebraMap ℚ ℝ)).symm
  have h (j) : x (e (S.S c j)) = 4*(t c j)*(t c j + 2) := by
    rw [S_eq]
    unfold pt
    unfold e; rw [Cubic.ofPt_symm_aff]
    simp [x, a, Point.mk]
    ring
  intro eq
  have t1 : 0 < x (e (S.S c i)) := by rw [h]; positivity
  have t2 : x (e (S.S c (i+1))) < 0 := by
    rw [h, t_next, sub_add_cancel]
    exact mul_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos ht)
  have t0 : 0 < x (e (w+w)) := by
    rw [map_add]
    exact pos_of_mul_pos_right (triple _ _) (mul_self_nonneg _)
  have he : e (w+w) + e (S.S c (i+1)) = e (S.S c i) := by
    rw [← map_add, eq, Signed.R, sub_add_cancel]
  have e' := triple (e (w+w)) (e (S.S c (i+1)))
  rw [he] at e'
  exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg t0 t2) t1).not_ge e'.le

open scoped ComplexConjugate Real

lemma real (y : H) : ((y:ℂ).re:ℂ) = y := by
  rw [← Complex.conj_eq_iff_re]
  let j := (Complex.conjAe.toAlgHom.restrictScalars ℚ).comp H.val
  have e : j = H.val := ext_on_B ℚ (beta_conj 0)
  exact DFunLike.congr_fun e y

def chart : Chart ℝ where
  emb := RingHom.toRatAlgHom {
    toFun := fun y => (y:ℂ).re
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun x y => Complex.ofReal_injective (by rw [Complex.ofReal_mul, real, real, real]; rfl)
  }
  u := Real.sqrt 11
  sq := Real.sq_sqrt (by norm_num)

lemma t_real : t chart 1 = 2 * Real.cos (4 * π / 11) := by
  apply Complex.ofReal_injective
  change ((B ℚ 1 : ℂ).re:ℂ) = _
  rw [real]
  change beta 1 = _
  push_cast
  rw [show (1:Five) = 0+1 by simp, beta_step, beta_zero, ξ_exp]
  rw [show 4 * (π:ℂ) / 11 = 2 * (2 * π / 11) by ring, Complex.cos_two_mul,
    Complex.cos, ← Complex.exp_neg]
  ring_nf

end Sign

open scoped Real
lemma test : S.Test := by
  have p := Real.pi_pos
  have m : 4 * π / 11 ∈ Set.Icc 0 π := ⟨by linarith, by linarith⟩
  refine ⟨Sign.chart, 1, Sign.noDouble _ _ ?_ ?_⟩
  · have e := Real.strictAntiOn_cos m
      (show π/2 ∈ Set.Icc 0 π from ⟨by linarith, by linarith⟩) (by linarith)
    rw [Real.cos_pi_div_two] at e
    rw [Sign.t_real]; linarith
  · have e := Real.strictAntiOn_cos
      (show π/3 ∈ Set.Icc 0 π from ⟨by linarith, by linarith⟩) m (by linarith)
    rw [Real.cos_pi_div_three] at e
    rw [Sign.t_real]; linarith

lemma local_two (c : Chart (Ω ℚ_[2])) : Solves c (quadratic S c) := by
  exact Dyad.soluble c S

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Point
