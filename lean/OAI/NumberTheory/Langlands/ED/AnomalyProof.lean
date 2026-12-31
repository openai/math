module

public import OAI.NumberTheory.Langlands.ED.Anomaly
import OAI.NumberTheory.Langlands.ED.Amplify.Amplification

/-!
# Amplification conclusion

Choosing an anchor if available, we now obtain all four properties.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections Amplify
open scoped ComplexConjugate ComplexOrder

variable [Division] {R : Arith} {s : Scalar R}
  {d e : Type} [Fintype d] [Fintype e]

namespace Scalar

variable (hs : s.Valid)

section Vertical

variable {D : Set (Width d)} {A : Diagram d R.B} (ha : s.Vertical D A)

/-- Vertical arena. -/
def Vertical.here (ha : s.Vertical D A) (hs : s.Valid) : Arena s d :=
  ⟨D, A, ha.family hs, ha.zero⟩

theorem Vertical.ready : Ready (ha.here hs) false (fun _ => false) :=
  fun h => by cases h

theorem Vertical.two (x y : d → ℂ) : twoPt (Amplify.rk (ha.here hs)) x y = 0 := by
  change dxy y y (dxy x x (euler brank D A)) 0 = 0
  rw [dxy, ha.dxy_eq, ha.dxy_eq, sub_self]

end Vertical

variable [Division.Laws] [PencilExtension.{0}]

variable {D : Set (Width d)} {A : Diagram d R.B}

section General

open Classical

variable {B : Arena s e} {f : Bool} {p : e → Bool}

/-- Generic normalization. -/
def normedAnomaly (hs : s.Valid) (B : Arena s e) (f : Bool) (p : e → Bool)
    (u v : e → ℂ) : ℂ :=
  if h : Nonempty s.Anchor then
    let c := Classical.choice h
    conj (anomaly (selected (c.vertical.here hs ⍟ B) f (adjoinTag p)) c.x c.y u v) / c.norm
  else 0

omit [Division.Laws] [PencilExtension] in
theorem Anchor.norm_pos (c : s.Anchor) : 0 < c.norm := Real.sqrt_pos.mpr c.pos

theorem Anchor.norm_sq (c : s.Anchor) :
    anomaly (Amplify.rk (c.vertical.here hs ⍟ c.vertical.here hs)) c.x c.y c.x c.y =
      (c.norm : ℂ)^2 := by
  apply Complex.ext
  · rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact (Real.sq_sqrt c.pos.le).symm
  · rw [← Complex.ofReal_pow, Complex.ofReal_im]
    exact Complex.conj_eq_iff_im.mp (anomaly_conj ..)

variable [R.Coherent]

variable (hb : Ready B f p) (u v : e → ℂ) (hq : twoPt (selected B f p) u v = 0)
include hb hq

theorem normalized_bound :
    ‖normedAnomaly hs B f p u v‖^2 ≤
      (onePt (selected B f p) u).re * (onePt (selected B f p) v).re := by
  have a := one_nonneg hb.state u
  have b := one_nonneg hb.state v
  unfold normedAnomaly
  split
  · rename_i h
    dsimp only
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    let c := Classical.choice h
    apply (div_le_iff₀ (pow_pos c.norm_pos 2)).mpr
    rw [mul_comm]
    have bound := (Live.initial hb).bound c.x c.y u v (c.vertical.two hs ..) hq
    rw [c.norm_sq, mul_assoc, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow] at bound
    have t := bound.1
    rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.mul_re, ← a.2, Complex.zero_im, zero_mul, sub_zero] at t
    exact t
  · simpa using mul_nonneg a.1 b.1

theorem normalized_factor (ha : s.Vertical D A) (x y : d → ℂ) :
    anomaly (selected (ha.here hs ⍟ B) f (adjoinTag p)) x y u v =
      s.vomega D A x y * conj (normedAnomaly hs B f p u v) := by
  change _ = normedAnomaly hs (ha.here hs) false (fun _ => false) x y * _
  unfold normedAnomaly
  split
  · rename_i h
    let c := Classical.choice h
    have nz : (c.norm : ℂ) ≠ 0 := by exact_mod_cast c.norm_pos.ne'
    dsimp only
    simp only [selected, Bool.false_eq_true, ite_false]
    rw [anomaly_conj, map_div₀, starRingEnd_self_apply, Complex.conj_ofReal,
      div_mul_div_comm, ← pow_two, eq_div_iff (pow_ne_zero _ nz),
      ← c.norm_sq hs, mul_comm]
    exact hb.minor (c.vertical.here hs) (c.vertical.here hs) (ha.here hs)
      c.x c.y c.x c.y x y u v
  · rename_i h
    rw [zero_mul]
    have bound := (Live.initial hb).bound x y u v (ha.two hs ..) hq
    have b : anomaly (Amplify.rk (ha.here hs ⍟ ha.here hs)) x y x y ≤ 0 := by
      apply Complex.le_def.mpr
      refine ⟨le_of_not_gt (fun ht => h ⟨⟨d,D,A,x,y,ha,ht⟩⟩), ?_⟩
      exact Complex.conj_eq_iff_im.mp (anomaly_conj ..)
    rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self] at bound
    have t := bound.trans (mul_nonpos_of_nonpos_of_nonneg b (mul_nonneg
      (one_nonneg hb.state _) (one_nonneg hb.state _)))
    exact Complex.normSq_eq_zero.mp (le_antisymm t.1 (Complex.normSq_nonneg _))

end General

variable [R.Coherent]

namespace Horizontal

variable {B : Diagram e R.B} (hb : s.Horizontal B)

def here (hb : s.Horizontal B) (hs : s.Valid) : Arena s e :=
  ⟨_, B, hb.family hs, Set.mem_univ _⟩

section

omit [Division.Laws]

theorem ready : Ready (hb.here hs) true (fun _ => true) :=
  fun _ => (hb.family hs).scales

theorem dxy_weight (x : e → ℂ) (W : Matrix e e ℂ) :
    dxy x x (selected (hb.here hs) true (fun _ => true)) W =
      brank (B 0) * gram B x x := by
  have f := hb.family hs
  change dxy x x (weight _ (euler bdeg Set.univ B)) W = _
  rw [dxy, f.weight_eq, f.weight_eq, map_add, add_sub_cancel_left,
    f.isDegree.toRect.diff, gram, mul_div_cancel₀ _ hb.ne]

theorem two (x y : e → ℂ) :
    twoPt (selected (hb.here hs) true (fun _ => true)) x y = 0 := by
  rw [twoPt, dxy, hb.dxy_weight, hb.dxy_weight, sub_self]

end

omit [R.Coherent]

theorem pair (ha : s.Vertical D A) (x y : d → ℂ) (u v : e → ℂ) :
    anomaly (selected (ha.here hs ⍟ hb.here hs) true (adjoinTag (fun _ => true))) x y u v /
      brank (B 0) = s.anomalyVH D A B x y u v := by
  rw [anomalyVH, ← ((ha.family hs).prod
    (hb.family hs)).isDegree.toRect.anomaly_weight]
  rfl

theorem omega (u v : e → ℂ) :
    normedAnomaly hs (hb.here hs) true (fun _ => true) u v / brank (B 0) =
      s.homega B u v := by
  unfold normedAnomaly homega
  split
  · rename_i h
    dsimp only
    rw [← hb.pair hs (Classical.choice h).vertical, Complex.star_def, map_div₀,
      Complex.conj_ofReal, div_right_comm]
  · rw [zero_div]

end Horizontal

include hs in
theorem positiveTests : s.PositiveTests where
  vBound ha x y := normalized_bound hs (ha.ready hs) x y (ha.two hs x y)
  hBound := by
    intro d _ B hb x y
    have t := normalized_bound hs (hb.ready hs) x y (hb.two hs x y)
    rw [onePt, onePt, hb.dxy_weight, hb.dxy_weight, Complex.mul_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at t
    rw [← hb.omega hs, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow,
      sq_abs, div_le_iff₀ (pow_pos hb.pos _)]
    refine t.trans (le_of_eq ?_)
    ring
  vv ha hb x y u v :=
    normalized_factor hs (hb.ready hs) u v (hb.two hs u v) ha x y
  vh ha hb x y u v := by
    rw [← hb.pair hs ha, normalized_factor hs (hb.ready hs) u v (hb.two hs u v) ha,
      ← hb.omega hs, map_div₀, Complex.conj_ofReal, mul_div_assoc]

end Scalar

/-- Anomaly API from the amplification argument. -/
public theorem anomalyAPI [Division.Laws] [PencilExtension.{0}] : AnomalyAPI where
  tests hs := Scalar.positiveTests hs

end OAI.NumberTheory.Langlands.ED
