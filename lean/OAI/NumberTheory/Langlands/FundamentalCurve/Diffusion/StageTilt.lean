module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Stage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
public import OAI.NumberTheory.Langlands.Sb.SbPair

/-!
# A relative grade estimate on two factors

Either axis active. On a passive grade window assume the induced cut
contains the tensor with some active cut. Apply tilt estimate toward that
cut. This will price the grade contribution even if the active cut is not
rational.
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open TimeGroup ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

namespace Axis

variable (i : Axis) {C : R.Bundle}

local notation "T" => Bundle.tensor C C

/-- Tensor, first argument on active axis. -/
def strip (i : Axis) {C : R.Bundle} (a b : C.Cut) : (C.tensor C).Cut :=
  match i with
  | .x => Sb.tensor b a
  | .y => Sb.tensor a b

/-- Cylinder at passive cut. -/
abbrev cyl (b : C.Cut) : (T).Cut := i.strip ⊤ b

theorem mono {a a' b b' : C.Cut} (ha : a ≤ a') (hb : b ≤ b') :
    i.strip a b ≤ i.strip a' b' := by
  cases i
  · exact Sb.tensor_mono hb ha
  · exact Sb.tensor_mono ha hb

theorem sup_left (a a' b : C.Cut) :
    i.strip (a ⊔ a') b = i.strip a b ⊔ i.strip a' b := by
  cases i
  · exact Sb.tensor_sup ..
  · exact Sb.sup_tensor ..

theorem sup_right (a b b' : C.Cut) :
    i.strip a (b ⊔ b') = i.strip a b ⊔ i.strip a b' := by
  cases i
  · exact Sb.sup_tensor ..
  · exact Sb.tensor_sup ..

@[simp] theorem cyl_top : i.cyl (⊤ : C.Cut) = ⊤ := by
  cases i <;> exact Sb.top_tensor_top ..

theorem strip_inf (a b : C.Cut) : i.strip a b = i.strip a ⊤ ⊓ i.cyl b := by
  cases i
  · simp only [cyl, strip, Sb.top_tensor, Sb.tensor_top]
    rw [inf_comm]
    exact Sb.tensor_eq_inf ..
  · simp only [cyl, strip, Sb.top_tensor, Sb.tensor_top]
    exact Sb.tensor_eq_inf ..

theorem rk_strip (a b : C.Cut) : rk (i.strip a b) = rk a * rk b := by
  rw [strip_inf]
  cases i
  · simp only [cyl, strip, Sb.top_tensor, Sb.tensor_top]
    rw [inf_comm,mul_comm]
    exact Sb.rk_cyl_inf ..
  · simp only [cyl, strip, Sb.top_tensor, Sb.tensor_top]
    exact Sb.rk_cyl_inf ..

theorem rational {b : C.Cut} (hb : C.Rational b) : (T).Rational (i.cyl b) := by
  cases i
  · exact hb.tensor C.rational_top
  · exact C.rational_top.tensor hb

end Axis

/-- Linear tilt. -/
def value (C : R.Bundle) (n : ℝ) (X : C.Cut) : ℝ :=
  (C.d X).toReal - n * rk X

variable [Ambient R] {C : R.Bundle}

omit [Ambient R] in
theorem real_d {X : C.Cut} (h : C.Rational X) : ((C.d X).toReal : EReal) = C.d X := by
  rw [h.d_eq, EReal.toReal_coe]

theorem value_super (n : ℝ) {X Y : C.Cut} (x : C.Rational X) (y : C.Rational Y) :
    value C n X + value C n Y ≤ value C n (X ⊓ Y) + value C n (X ⊔ Y) := by
  have h : (C.d X).toReal + (C.d Y).toReal ≤
      (C.d (X ⊓ Y)).toReal + (C.d (X ⊔ Y)).toReal := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add,
      real_d x, real_d y, real_d (x.inf y), real_d (x.sup y)]
    exact (C.degree.supermod X Y).trans_eq (add_comm ..)
  unfold value
  linarith only [h, congrArg (n*·) (Ranked.rk_sup_add_rk_inf X Y)]

namespace Axis

variable (i : Axis)

local notation "T" => Bundle.tensor C C

private theorem tilt [Jet.TiltAPI] {p q : C.Cut} (p₀ : C.Rational p)
    (q₀ : C.Rational q) (le : p ≤ q)
    {X : (T).Cut} (lo : i.cyl p ≤ X) (hi : X ≤ i.cyl q)
    {M n} (b : Jet.Budget C p q M 0) (n₀ : 0 ≤ n) (a : C.Cut) :
    (T).d X - (T).d (i.cyl p) ≤
      ((n * dist X (grCut (i.cyl p) (i.cyl q) (i.strip a ⊤)) +
        C.degree.reg n a * (rk q - rk p) + C.rank * M : ℝ) : EReal) := by
  have h := Jet.TiltAPI.tiltLaws C C p q
  cases i <;> simp only [cyl, strip, Sb.tensor_top, Sb.top_tensor] at lo hi ⊢
  · exact h.simple' p₀ q₀ le lo hi b n₀ a
  · exact h.simple p₀ q₀ le lo hi b n₀ a

/-- Price contribution of passive interval. -/
theorem increment [Jet.TiltAPI] {p q : C.Cut} (p₀ : C.Rational p)
    (q₀ : C.Rational q) (le : p ≤ q)
    {X : (T).Cut} (x : (T).Rational X)
    {M n} (b : Jet.Budget C p q M 0) (n₀ : 0 ≤ n) (a : C.Cut)
    (contain : i.strip a q ≤ grCut (i.cyl p) (i.cyl q) X) :
    value (T) n (X ⊓ i.cyl q) - value (T) n (X ⊓ i.cyl p) ≤
      (C.degree.reg n a - n*rk a) * (rk q - rk p) + C.rank * M := by
  have pq : i.cyl p ≤ i.cyl q := i.mono le_rfl le
  have rp := i.rational p₀
  have rq := x.inf (i.rational q₀)
  let g := grCut (i.cyl p) (i.cyl q)
  have rg : (T).Rational (g X) := rq.sup rp
  have h : value (T) n (X ⊓ i.cyl q) - value (T) n (X ⊓ i.cyl p) ≤
      value (T) n (g X) - value (T) n (i.cyl p) := by
    rw [le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add']
    have hs := value_super n rq rp
    rw [inf_assoc, inf_eq_right.mpr pq] at hs
    exact hs
  apply h.trans
  let Y := g (i.strip a ⊤)
  have d : ((T).d (g X)).toReal - ((T).d (i.cyl p)).toReal ≤
      n * dist (g X) Y + C.degree.reg n a * (rk q - rk p) + C.rank * M := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_sub, real_d rg, real_d rp]
    exact i.tilt p₀ q₀ le le_grCut (grCut_le pq) b n₀ a
  have y : Y ≤ g X := sup_le ((i.strip_inf a q).symm.le.trans contain) le_grCut
  rw [dist_comm, dist_eq_rdist, rdist_of_le y] at d
  have r : rk Y - rk (i.cyl p) = rk a * (rk q - rk p) := by
    dsimp only [Y,g]
    rw [rk_grCut_sub pq, ← strip_inf, ← strip_inf, rk_strip, rk_strip, mul_sub]
  unfold value
  linarith only [d, congrArg (n*·) r]

end Axis
end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
