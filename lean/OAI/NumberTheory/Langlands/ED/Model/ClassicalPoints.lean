module

public import OAI.NumberTheory.Langlands.ED.Model
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Classical points

Identify algebraic points of the model with the usual Weierstrass
curve points of Mathlib.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Model

open WeierstrassCurve Affine
open scoped Classical

abbrev Closed := C BaseAlg

def W : Affine BaseAlg := ⟨0, 0, 0, -1, 0⟩

instance : W.IsElliptic where
  isUnit := by rw [isUnit_iff_ne_zero]; norm_num [Δ, b₂, b₄, b₆, b₈, W]

lemma good {x y : BaseAlg} :
    W.Nonsingular x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [← equation_iff_nonsingular, equation_iff]
  simp [W, sub_eq_add_neg]

abbrev G := W.Point

def realize : G → Closed
  | .zero => origin _
  | .some x y h => finitePt x y (good.mp h)

lemma rep_zero : Rep (realize 0) 1 0 0 := rep_origin

lemma rep_some {x y} (h) : Rep (realize (.some x y h)) x 1 y := rep_finite (good.mp h)

namespace Rep

variable {x t y x' y' : BaseAlg} {p : Closed}

lemma ne_origin (h : Rep p x t y) (ht : t ≠ 0) : p ≠ origin _ := by
  rintro rfl
  obtain ⟨a, _, e, _⟩ := rep_origin.ratio h
  exact ht (e.symm.trans (mul_zero _))

lemma affine_unique (h : Rep p x 1 y) (g : Rep p x' 1 y') : x = x' ∧ y = y' := by
  obtain ⟨a, rfl, c, rfl⟩ := h.ratio g
  rw [mul_one] at c
  simp [c]

lemma good (h : Rep p x 1 y) : W.Nonsingular x y :=
  Model.good.mpr (by simpa using h.eqn)

lemma normalize (h : Rep p x t y) (ht : t ≠ 0) :
    Rep p (x/t) 1 (y/t^2) := by
  simpa [ht, div_eq_inv_mul, inv_pow] using h.scale (Units.mk0 t ht)⁻¹

lemma origin (h : Rep p x 0 y) : p = Model.origin _ := by
  obtain rfl : y = 0 := by simpa using h.eqn
  have hx : x ≠ 0 := by
    obtain ⟨_, _, e⟩ := h.coprime
    rintro rfl
    simp at e
  exact h.eq (by simpa using rep_origin.scale (Units.mk0 x hx))

end Rep

lemma realize_inj : Function.Injective realize := by
  rintro (_|⟨x, y, h⟩) (_|⟨x', y', h'⟩) e
  · rfl
  · exact ((rep_some h').ne_origin one_ne_zero e.symm).elim
  · exact ((rep_some h).ne_origin one_ne_zero e).elim
  · obtain ⟨rfl, rfl⟩ := (rep_some h).affine_unique (e.symm ▸ rep_some h')
    rfl

lemma realize_surj : Function.Surjective realize := by
  intro p
  obtain ⟨x, t, y, h⟩ := has_rep p
  by_cases ht : t = 0
  · subst t; exact ⟨0, h.origin.symm⟩
  replace h := h.normalize ht
  exact ⟨_, (rep_some h.good).eq h⟩

/-- Identification with Weierstrass points. -/
def group : Closed ≃ G := (Equiv.ofBijective realize ⟨realize_inj, realize_surj⟩).symm

@[simp] lemma group_realize (p) : group (realize p) = p := group.apply_symm_apply _
@[simp] lemma realize_group (p) : realize (group p) = p := group.symm_apply_apply _

lemma Rep.some {p : G} {x y} (h : Rep (realize p) x 1 y) :
    p = .some x y h.good := realize_inj (h.eq (rep_some _))

lemma negY (x y) : W.negY x y = -y := by simp [W, Affine.negY]
lemma addX (x x' m) : W.addX x x' m = m^2 - x - x' := by simp [W]
lemma addY (x x' y m) : W.addY x x' y m = m * (x - W.addX x x' m) - y := by
  rw [Affine.addY, negY, negAddY]; ring

lemma Rep.chord {p q : G} {x x' y y'} (h : Rep (realize p) x 1 y) (g : Rep (realize q) x' 1 y')
    (ne : x ≠ x') {m} (hm : (y-y')/(x-x') = m) {z} (hz : m^2 - x - x' = z) :
    Rep (realize (p+q)) z 1 (m * (x-z) - y) := by
  rw [h.some, g.some, Point.add_of_X_ne ne]
  have a : W.slope x x' y y' = m := (slope_of_X_ne ne).trans hm
  subst z
  rw [← a, ← addX, ← addY]
  exact rep_some _

section Rotation

def I : BaseAlg := K0.I

lemma I_sq : I ^ 2 = -1 := (sq _).trans K0.I_mul_I

lemma I_inv : I⁻¹ = -I := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_neg, ← sq, I_sq, neg_neg]

lemma I_ne : I ≠ 0 := by
  intro h
  simpa [h] using I_sq

def turn : G → G
  | .zero => 0
  | .some x y h => .some (-x) (I*y) <| good.mpr (by
      rw [mul_pow, good.mp h, I_sq]; ring)

lemma turn_twice (p : G) : turn (turn p) = -p := by
  cases p with
  | zero => rfl
  | some x y h =>
    rw [turn, turn, Point.neg_some, Point.some.injEq,
      negY, neg_neg, ← mul_assoc, ← sq, I_sq, neg_one_mul]
    exact ⟨rfl, rfl⟩

lemma turn_negY (x y y') : I*y = W.negY (-x) (I*y') ↔ y = W.negY x y' := by
  rw [negY, negY, ← mul_neg, mul_right_inj' I_ne]

lemma turn_slope (x x' y y') :
    W.slope (-x) (-x') (I*y) (I*y') = -I * W.slope x x' y y' := by
  rw [slope, slope, neg_inj, turn_negY]
  split
  · split
    · rw [mul_zero]
    · rw [negY, negY, ← mul_neg, ← mul_sub,
        div_eq_mul_inv, div_eq_mul_inv, mul_inv, I_inv]
      unfold W
      ring
  rw [← mul_sub, show -x - -x' = -(x-x') by ring, div_neg, mul_div_assoc, neg_mul]

lemma turn_add (p q : G) : turn (p+q) = turn p + turn q := by
  cases p with
  | zero => rw [turn, ← Point.zero_def, zero_add, zero_add]
  | some x y h =>
    cases q with
    | zero =>
      rw [← Point.zero_def, add_zero,
        show turn 0 = 0 from rfl, add_zero]
    | some x' y' h' =>
      rw [turn, turn]
      by_cases e : x = x' ∧ y = W.negY x' y'
      · rw [Point.add_of_Y_eq e.1 e.2,
          Point.add_of_Y_eq (neg_inj.mpr e.1) ((turn_negY ..).mpr e.2)]
        rfl
      rw [Point.add_some e, Point.add_some (by rwa [turn_negY, neg_inj]),
        turn, Point.some.injEq, turn_slope, addY, addY, addX, addX, mul_pow, neg_sq, I_sq]
      constructor <;> ring

lemma Rep.turn {p : G} {x t y} (h : Rep (realize p) x t y) :
    Rep (realize (turn p)) (-x) t (I*y) := by
  cases p with
  | zero =>
    obtain ⟨a, rfl, rfl, rfl⟩ := rep_zero.ratio h
    simpa [Model.turn] using rep_zero.scale (-a)
  | some x' y' g =>
    obtain ⟨a, rfl, rfl, rfl⟩ := (rep_some g).ratio h
    rw [Model.turn, ← mul_neg, mul_left_comm I]
    exact (rep_some _).scale a

end Rotation
end OAI.NumberTheory.Langlands.ED.Model
