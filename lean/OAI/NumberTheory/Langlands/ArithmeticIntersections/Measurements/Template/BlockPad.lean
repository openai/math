module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Blur

/-!
# Precomposition cost with halo widening

A widened frame with a larger halo covers another even with perturbation
of the shear entries, provided the error is tiny when projected outside
that larger halo. This permits remote frame precomposition at no cost on
the asymptotic scale.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.BlockPad

open Reel Filter

variable {p : ℕ} [Fact p.Prime] (r : Request p)

abbrev HaloInk (r : Request p) := Ink r.Y r.Y (QpBar p)
abbrev ShearInk (r : Request p) := Ink r.X r.Y (QpBar p)

def negativeFilm (A : HaloInk r) (M : ShearInk r) : Twist p r.block r.block :=
  (r.swell A).seq (Twist.frame r.r r.s M)

abbrev shiftX := Twist.shift p r.X r.r
abbrev shiftY := Twist.shift p r.Y r.s
abbrev gain := Twist.shift p r.Y r.gain
abbrev wide (A : HaloInk r) := A.widen r.gain

open Matrix (fromBlocks)

lemma film (A M n) :
    (negativeFilm r A M).hom n =
      fromBlocks ((shiftX r).hom n) 0 (M n * (shiftX r).hom n)
        ((shiftY r).hom n * (wide r A).hom n) := by
  change fromBlocks 1 0 (M n) 1 *
      fromBlocks ((shiftX r).hom n) 0 0 ((shiftY r).hom n) *
      fromBlocks 1 0 0 ((wide r A).hom n) = _
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

private lemma commute {I : Type} [Fintype I] [DecidableEq I] (a : QpBar p)
    (M : Matrix I I (QpBar p)) : M * (a • 1) = (a • 1) * M := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

private lemma compose :
    ∀ᶠ n in atTop, ∀ A M B N,
      (negativeFilm r B N).inv n * (negativeFilm r A M).hom n =
      fromBlocks 1 0
        ((shiftY r).inv n * ((wide r B).inv n * (M n - N n)) * (shiftX r).hom n)
        ((wide r B).inv n * (wide r A).hom n) := by
  have gx : (shiftX r).Good := Twist.good_shift
  have gy : (shiftY r).Good := Twist.good_shift
  filter_upwards [gx.left, gy.left] with n x y A M B N
  rw [film]
  have eq : (negativeFilm r B N).inv n =
      fromBlocks 1 0 0 ((wide r B).inv n) *
        (fromBlocks ((shiftX r).inv n) 0 0 ((shiftY r).inv n) *
          fromBlocks 1 0 (-N n) 1) := rfl
  rw [eq, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
    zero_add, add_zero, x]
  rw [← Matrix.mul_assoc ((shiftY r).inv n), y, Matrix.one_mul]
  have c : (wide r B).inv n * (shiftY r).inv n = (shiftY r).inv n * (wide r B).inv n :=
    commute ..
  rw [← Matrix.mul_assoc, c, ← Matrix.add_mul, neg_add_eq_sub]
  simp only [Matrix.mul_assoc]

private lemma jumps :
    ∀ᶠ n in atTop, ∀ A B : HaloInk r, B n * A n = A n →
      (wide r B).inv n * (wide r A).hom n =
      (wide r B).inv n * (1 - A n) + A n := by
  have g : (gain r).Good := Twist.good_shift
  filter_upwards [g.right] with n hx A B h
  have inv : (wide r B).inv n * A n = (gain r).inv n * A n := by
    change (1 - B n + (gain r).inv n * B n) * _ = _
    rw [add_mul, sub_mul, one_mul, mul_assoc, h, sub_self, zero_add]
  have c : (wide r B).inv n * (gain r).hom n = (gain r).hom n * (wide r B).inv n :=
    commute ..
  change (wide r B).inv n * (1 - A n + (gain r).hom n * A n) = _
  rw [mul_add, ← mul_assoc, c, mul_assoc, inv, ← mul_assoc, hx, one_mul]

lemma cost (hc : r.f.Clean) {δ : ℝ} {A : HaloInk r} (ha : A.Halo δ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (B : HaloInk r) (M N : ShearInk r),
      Tally n (B n) 0 → B n * A n = A n →
      Tally n (M n - N n) r.f.cost →
      Tally n ((1 - B n) * (M n - N n)) (-r.gain) →
      Tally n ((negativeFilm r B N).inv n * (negativeFilm r A M).hom n) ε := by
  have gg : (gain r).inv.Bound (-r.gain) := Twist.shift_inv_bound
  have gx : (shiftX r).hom.Bound r.r := Twist.shift_bound
  have gy : (shiftY r).inv.Bound (-r.s) := Twist.shift_inv_bound
  have gc : -r.gain + (1 / 4) ≤ 0 := by
    unfold Request.gain
    linarith [Request.cost_nonneg hc]
  filter_upwards [compose r, jumps r, ha.bound.eventually he,
    gg.eventually (show -r.gain < -r.gain + 1 / 4 by linarith),
    gx.eventually (show r.r < r.r + 1 / 4 by linarith),
    gy.eventually (show -r.s < -r.s + 1 / 4 by linarith)] with
    n prod jump tally gv xv yv B M N tb hits size tiny
  rw [prod, jump _ _ hits]
  have zero : Tally n ((wide r B).inv n) 0 :=
    .add (.sub .one tb) ((gv.mul tb).mono (by linarith))
  refine .blocks (.mono .one he.le) .zero ?_
    (.add ((zero.mul (.sub (.mono .one he.le) tally)).mono (zero_add _).le) tally)
  have err : Tally n ((wide r B).inv n * (M n - N n)) (-r.gain + 1 / 4 + r.f.cost) := by
    change Tally _ ((1 - B n + (gain r).inv n * B n) * (M n - N n)) _
    rw [Matrix.add_mul]
    exact .add (tiny.mono (by linarith [hc.nonneg])) (((gv.mul tb).mul size).mono (by linarith))
  refine ((yv.mul err).mul xv).mono ?_
  unfold Request.gain Request.cost
  linarith [(neg_le_abs r.s).trans (le_max_right |r.r| _),
    (le_abs_self r.r).trans (le_max_left _ |r.s|), hc.nonneg]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.BlockPad
