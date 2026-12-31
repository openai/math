module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Assignment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.Valid.MeasuredFrame

/-! # Gaussian pairs interface

P1 D:pairs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open ProbabilityTheory

universe u

section

variable {I : Type} {c : Clock I} {K : Ac.{u}} [Tensor K] [Abel K]
  [Measured K] [LengthComplete K] [TensorMeasured K] {F : Frame c K}
  (x y : Assignment F)

namespace Assignment

/-- Euclidean wedge spanned by two Gaussian charges. Possibly degenerate. -/
structure Wedge where
  S : Set ℂ
  u : ℂ
  v : ℂ
  put : ℂ → Assignment F
  zero_mem : 0 ∈ S
  u_mem : u ∈ S
  v_mem : v ∈ S
  add_mem {a b : ℂ} : a ∈ S → b ∈ S → a + b ∈ S
  smul_mem {t : ℝ} {a : ℂ} : 0 ≤ t → a ∈ S → t • a ∈ S
  span {a : ℂ} : a ∈ S → ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s • u + t • v = a
  put_zero : put 0 = 0
  put_u : put u = x
  put_v : put v = y
  put_add {a b : ℂ} : a ∈ S → b ∈ S → put (a + b) = put a + put b
  put_smul {t : ℝ} {a : ℂ} : 0 ≤ t → a ∈ S → put (t • a) = (put a).scale t
  gaussian {a} : a ∈ S → (put a).Gaussian (‖a‖^2)
  d_put {a b} : a ∈ S → b ∈ S → (put a).d (put b) = ‖a-b‖

/-- Conclusions for a pair of Gaussian charges with rates v,w. -/
structure PairLaw (v w : ℝ) : Prop where
  ip_left : x.ip x = v
  ip_right : y.ip y = w
  dist_sq (X : PureWire c) : dist (x.flag X) (y.flag X) ^ 2 =
    X.mass * X.duration * (x.d y) ^ 2
  law (X : PureWire c) (a b : ℝ) :
    ((x.flag X).pairLaw (y.flag X)).map (fun p => a*p.1 + b*p.2) =
      ENNReal.ofReal X.mass • gaussianReal 0
        (X.duration * (a^2 * v + 2*(a*b)*(x.ip y) + b^2 * w)).toNNReal
  sub_law (X : PureWire c) :
    ((x.flag X).pairLaw (y.flag X)).map (fun p => p.2 - p.1) =
      ENNReal.ofReal X.mass • gaussianReal 0 (X.duration * (x.d y)^2).toNNReal
  add : (x + y).Gaussian (v + 2 * (x.ip y) + w)
  scale_left (a : ℝ) (ha : 0 ≤ a) : (x.scale a).Gaussian (a^2 * v)
  wedge : Nonempty (Wedge x y)

section
omit [TensorMeasured K]

@[simp] theorem d_self : x.d x = 0 := by simp [d]

theorem d_nonneg : 0 ≤ x.d y :=
  div_nonneg dist_nonneg (Real.sqrt_nonneg _)

theorem d_comm : x.d y = y.d x := by rw [d, d, dist_comm]

theorem d_triangle (z : Assignment F) : x.d z ≤ x.d y + y.d z := by
  rw [d,d,d, ← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle ..) (Real.sqrt_nonneg _)

end

theorem PairLaw.d_eq_zero {x y : Assignment F} {v w : ℝ}
    (h : PairLaw x y v w) : x.d y = 0 ↔ x = y := by
  refine ⟨fun e => Assignment.ext fun X => ?_, fun he => he ▸ d_self x⟩
  apply dist_eq_zero.mp
  simpa [e] using h.dist_sq X

theorem Wedge.put_eq {x y : Assignment F} (p : Wedge x y) {a} (ha : a ∈ p.S) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ p.put a = x.scale s + y.scale t := by
  obtain ⟨s,t,hs,ht,rfl⟩ := p.span ha
  refine ⟨s,t,hs,ht,?_⟩
  rw [p.put_add (p.smul_mem hs p.u_mem) (p.smul_mem ht p.v_mem),
    p.put_smul hs p.u_mem, p.put_u, p.put_smul ht p.v_mem, p.put_v]

end Assignment

end

class PairAPI : Prop where
  pair {I : Type} {c : Clock I} {K : Ac.{u}} [Tensor K] [Abel K] [Measured K]
      [LengthComplete K] [TensorMeasured K] {F : Frame c K} (h : F.Valid)
      {x y : Assignment F} {v w : ℝ}
      (hx : x.Gaussian v) (hy : y.Gaussian w) : x.PairLaw y v w

variable {I : Type} {c : Clock I} {K : Ac.{u}} [Tensor K] [Abel K]
  [Measured K] [LengthComplete K] [TensorMeasured K] {F : Frame c K}
  [PairAPI.{u}] (h : F.Valid) {x y : Assignment F} {v w : ℝ}

include h

namespace Assignment

theorem Gaussian.rate (hx : x.Gaussian v) : x.ip x = v :=
  (PairAPI.pair h hx hx).ip_left

theorem Gaussian.unique (hx : x.Gaussian v) (hx' : x.Gaussian w) : v = w :=
  (hx.rate h).symm.trans (hx'.rate h)

theorem Wedge.norm_u (p : Wedge x y) (hx : x.Gaussian v) : ‖p.u‖^2 = v := by
  have hu := p.gaussian p.u_mem
  rw [p.put_u] at hu
  exact hu.unique h hx

theorem Wedge.norm_v (p : Wedge x y) (hy : y.Gaussian w) : ‖p.v‖^2 = w := by
  have hv := p.gaussian p.v_mem
  rw [p.put_v] at hv
  exact hv.unique h hy

end Assignment

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
