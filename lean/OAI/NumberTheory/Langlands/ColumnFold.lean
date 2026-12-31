module

public import OAI.NumberTheory.Langlands.Column
public import OAI.NumberTheory.Langlands.SplitBook.SplitBasic

/-!
# Folding a column

A split column remains split upon projection along an idempotent `e`
if its image was suitably disjoint from `e`. Conversely, whenever
the projected column is split, we have full control of the sum:
`[x] + [e] = [(1-e)x] + [e]`, the effect of a fold along `e`.

Also `CSplit`: split mono column. Used for rectangles against a
square matrix SplitBook.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

section

/-- A fold along `u` (with opposite `v`) sends `x` to `y`. Notably
`(x + u) + v = y`. -/
structure ConeFold {S : Type*} [Dist S] [Zero S] (u v x y : S) : Prop where
  transverse : ConeTransverse u v y
  pair : pairing x u = 0
  add_eq : coneAdd x u = coneAdd y u

variable {S : Type*} [MetricSpace S] [Zero S] [CAT0Cone S] {u v x y : S}

namespace ConeFold

variable (h : ConeFold u v x y)
include h

theorem eq : coneAdd (coneAdd x u) v = y := by
  rw [h.add_eq]
  exact h.transverse.parallel.cancel

theorem parallel : ConeParallel u v (coneAdd x u) := by
  rw [h.add_eq]
  exact h.transverse.parallel.translate

theorem pair_sum : pairing (coneAdd x u) v = -pairing v v := by
  rw [h.parallel.pairing_right, h.add_eq,
    h.transverse.parallel.pairing_add h.transverse.opp.parallel_left,
    h.transverse.left, zero_add, h.transverse.opp.pairing_self_eq]

theorem pair_self : pairing x x = pairing y y := by
  have h₁ := congrArg (fun z : S => pairing z z) h.add_eq
  rwa [pairing_coneAdd_self, pairing_coneAdd_self, h.pair, h.transverse.left,
    add_left_inj, add_left_inj] at h₁

theorem radius : dist x 0 = dist y 0 :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [← pairing_self, ← pairing_self, h.pair_self])

/-- Can scale the folded directions down. -/
theorem dilate_fold {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ConeFold u v (dilate r x) (dilate r y) where
  transverse := h.transverse.smul _
  pair := by rw [pairing_dilate _ _ hr, h.pair, mul_zero]
  add_eq := by
    have aux (z : S) :
        coneAdd (dilate r (coneAdd z u)) (dilate (1 - r) u) =
        coneAdd (dilate r z) u := by
      rw [dilate_coneAdd _ _ hr, coneAdd_flow _ _ hr (sub_nonneg.mpr hr')]
      simp
    rw [← aux x, ← aux y, h.add_eq]

end ConeFold

end

variable {R I A B : Type*} [Ring R] [Fintype I]

/-- Split mono: a matrix admitting a left inverse. -/
def CSplit [DecidableEq A] (x : Matrix I A R) : Prop :=
  ∃ f : Matrix A I R, f * x = 1

namespace CSplit

variable [DecidableEq A]

theorem reg [Fintype A] {x : Matrix I A R} (h : CSplit x) : CReg x := by
  obtain ⟨f, h⟩ := h
  exact ⟨f, by rw [Matrix.mul_assoc, h, Matrix.mul_one]⟩

theorem of_mul [Fintype B] {x : Matrix I B R} {y : Matrix B A R}
    (h : CSplit (x * y)) : CSplit y := by
  obtain ⟨f, h⟩ := h
  exact ⟨f * x, by rw [Matrix.mul_assoc, h]⟩

theorem mul [Fintype B] [DecidableEq B] {x : Matrix I B R} {y : Matrix B A R}
    (hx : CSplit x) (hy : CSplit y) : CSplit (x * y) := by
  obtain ⟨f, hx⟩ := hx
  obtain ⟨g, hy⟩ := hy
  exact ⟨g * f, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc f, hx, Matrix.one_mul, hy]⟩

theorem one [DecidableEq I] : CSplit (1 : Matrix I I R) := ⟨1, Matrix.one_mul _⟩

theorem of_isUnit [Fintype A] {x : Matrix A A R}
    (h : IsUnit x) : CSplit x := ⟨_, h.unit.inv_mul⟩

end CSplit

variable [Fintype A]

theorem idem_of_split [DecidableEq A] {x : Matrix I A R} {f : Matrix A I R}
    (h : f * x = 1) : IsIdempotentElem (x * f) :=
  idem_of_mul_mul (by rw [Matrix.mul_assoc, h, Matrix.mul_one])

namespace SplitBook

open Langlands

variable {S : Type*} [MetricSpace S] [Zero S] [CAT0Cone S]
  (P : SplitBook (Matrix I I R) S)

theorem cpos_opposite [DecidableEq A] {x : Matrix I A R} {f : Matrix A I R}
    (h : f * x = 1) : ConeOpposite (P.cpos x) (P.cneg f) := by
  rw [P.cpos_split h, P.cneg_split h]
  exact P.opposite (idem_of_split h)

theorem cpos_transverse {e : Matrix I I R} (he : IsIdempotentElem e)
    {x : Matrix I A R} (hx : CReg x) (h : e * x = 0) :
    ConeTransverse (P.pos e) (P.neg e) (P.cpos x) := by
  obtain ⟨y, hy⟩ := hx
  rw [P.cpos_eq hy]
  exact P.pos_transverse he (idem_of_mul_mul hy).vreg
    (by rw [← Matrix.mul_assoc, h, Matrix.zero_mul])

theorem cneg_transverse {e : Matrix I I R} (he : IsIdempotentElem e)
    {f : Matrix A I R} (hf : CReg f) (h : f * e = 0) :
    ConeTransverse (P.pos e) (P.neg e) (P.cneg f) := by
  obtain ⟨y, hy⟩ := hf
  rw [P.cneg_eq hy]
  exact P.neg_transverse he (idem_of_mul_mul' hy).vreg
    (by rw [Matrix.mul_assoc, h, Matrix.mul_zero])

variable [DecidableEq A]

/-- Fold of the positive reading along an idempotent direction.
The split hypothesis is on the result column. -/
theorem cpos_fold {e : Matrix I I R} (he : IsIdempotentElem e)
    {x y : Matrix I A R} (h : y = x - e * x) (hy : CSplit y) :
    ConeFold (P.pos e) (P.neg e) (P.cpos x) (P.cpos y) := by
  have ey : e * y = 0 := by
    rw [h, Matrix.mul_sub, ← Matrix.mul_assoc, he.eq, sub_self]
  obtain ⟨f, fy, fe⟩ : ∃ f : Matrix A I R, f * y = 1 ∧ f * e = 0 := by
    obtain ⟨g, hg⟩ := hy
    exact ⟨g - g * e,
      by rw [Matrix.sub_mul, hg, Matrix.mul_assoc, ey, Matrix.mul_zero, sub_zero],
      by rw [Matrix.sub_mul, Matrix.mul_assoc, he.eq, sub_self]⟩
  have fx : f * x = 1 := by
    rw [← fy, h, Matrix.mul_sub, ← Matrix.mul_assoc, fe, Matrix.zero_mul, sub_zero]
  let p := x * f
  have hp : IsIdempotentElem p := idem_of_split fx
  have pe : p * e = 0 := by rw [show p = _ from rfl, Matrix.mul_assoc, fe, Matrix.mul_zero]
  constructor
  · exact P.cpos_transverse he hy.reg ey
  · rw [P.cpos_split fx, pairing_comm]
    exact (P.pos_transverse hp he.vreg pe).left
  · let q := y * f
    have hq : IsIdempotentElem q := idem_of_split fy
    have hqp : q = p - e * p := by
      dsimp [p, q]
      rw [h, Matrix.sub_mul, Matrix.mul_assoc]
    let d := e - e * p
    have ed : e * d = d := by
      dsimp [d]
      rw [mul_sub, ← mul_assoc, he.eq]
    have de : d * e = e := by
      dsimp [d]
      rw [sub_mul, mul_assoc, pe, mul_zero, sub_zero, he.eq]
    have hd : IsIdempotentElem d := by
      calc d * d = d * (e * d) := by rw [ed]
           _ = d := by rw [← mul_assoc, de, ed]
    have pd : p * d = 0 := by rw [← ed, ← mul_assoc, pe, zero_mul]
    have dp : d * p = 0 := by
      dsimp [d]
      rw [sub_mul, mul_assoc, hp.eq, sub_self]
    have qe : q * e = 0 := by rw [hqp, sub_mul, mul_assoc, pe, mul_zero, sub_self]
    have eq : e * q = 0 := by rw [hqp, mul_sub, ← mul_assoc, he.eq, sub_self]
    have sum : p + d = q + e := by dsimp [d]; rw [hqp, ← add_sub_assoc, sub_add_eq_add_sub]
    rw [P.cpos_split fx, P.cpos_split fy]
    change coneAdd (P.pos p) (P.pos e) = coneAdd (P.pos q) (P.pos e)
    rw [← P.pos_add hq he qe eq, ← sum, P.pos_add hp hd pd dp,
      P.pos_eq_of_mul hd.vreg he.vreg ⟨_, de⟩ ⟨_, ed⟩]

/-- Composition form of the fold. Given a direction and a retraction, composing
via the retraction and subtracting the direction amounts to projecting.
The target column should be split. -/
theorem cpos_comp [Fintype B] [DecidableEq B]
    {x : Matrix I A R} {f : Matrix A I R} (hf : f * x = 1)
    {y z : Matrix I B R} (h : z = y - x * (f * y)) (hz : CSplit z) :
    ConeFold (P.cpos x) (P.cneg f) (P.cpos y) (P.cpos z) := by
  rw [P.cpos_split hf, P.cneg_split hf]
  exact P.cpos_fold (idem_of_split hf) (by rw [Matrix.mul_assoc, ← h]) hz

end SplitBook

end OAI.NumberTheory.Langlands
