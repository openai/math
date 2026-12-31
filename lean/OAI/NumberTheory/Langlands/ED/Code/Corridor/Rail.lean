module

public import OAI.NumberTheory.Langlands.ED.Code.Corridor.Tunnel

/-!
# Transporting samples to frame coordinates

A curve section is sampled on a family of twists, dividing by the
usual phase in the tower parameter. We convert to an untwisted frame
sample by joint translation. This gives the desired crossing factorization
varying with the parameter. On each side, the factor is a transverse
unary interpolation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

namespace Corridor

namespace Arm

def offset (A : Arm) (u a : Plane) := twist A.B u A.p a / A.d
def height (A : Arm) (u a : Plane) := -twist A.B u A.r a / A.e

lemma offset_add (A : Arm) (u a y) :
    A.offset (u+y) a = A.offset u a + (vp A.p ⬝ᵥ y)/A.d := by
  rw [offset, offset, twist, twist, ← add_assoc, dotProduct_add, add_div]

lemma height_add (A : Arm) (u a y) :
    A.height (u+y) a = A.height u a + (-(vp A.r ⬝ᵥ y))/A.e := by
  rw [height, height, twist, twist, ← add_assoc, dotProduct_add,
    neg_add, add_div]

lemma turn_point (A : Arm) (t u) :
    vp (turn A.p) ⬝ᵥ A.point t u = A.d * u := by
  have hd : det₂ A.p A.p = 0 := by
    have := det₂_switch A.p A.p
    omega
  rw [point, along, dotProduct_add, dotProduct_smul, dotProduct_smul,
    ← cast_dot, ← det₂, r, det_perp, ← cast_dot, ← det₂, hd, Int.cast_zero, smul_zero,
    add_zero, smul_eq_mul, mul_comm, d]

end Arm

namespace Good

variable {A : Arm}

lemma point_offset (h : Good A) (u a) (t) :
    A.point (t+A.offset u a) (A.height u a) =
      along A.p a t + unpull A.B u := by
  have hp : A.point (A.offset u a) (A.height u a) = a + unpull A.B u := by
    rw [Arm.offset, Arm.height, twist, twist, h.point_unpull, unpull_add, unpull_mp h.neg.ne]
  rw [← zero_add (A.height u a), A.point_add, hp, Arm.point, along, along, zero_smul]
  abel

lemma distinct_height (h : Good A) (u) {ι : Type} {a : ι → Plane} (hd : Distinct A.p a) :
    Function.Injective (red ∘ fun i => A.height u (a i)) := by
  have ht i : vp (turn A.p) ⬝ᵥ a i =
      A.d * A.height u (a i) - vp (turn A.p) ⬝ᵥ unpull A.B u := by
    rw [← A.turn_point (0 + A.offset u (a i)), h.point_offset, along_zero, dotProduct_add]
    abel
  intro i j hij
  apply hd
  dsimp only
  rw [ht, ht, red_eq_iff, sub_sub_sub_cancel_right, ← mul_sub]
  exact (period_intCast _).mul (red_eq_iff.mp hij)

end Good

variable [Phases] [Division] [TorsionData] [UnaryLaws]

abbrev Arm.curve (A : Arm) (u a) := curveCode A.B u A.p a

namespace Good

variable {A : Arm}

/-- Shift to frame coordinates. -/
def shift (h : Good A) (u a) : A.curve u a ≃ₗ[K0] A.V where
  toFun f := ⟨fun t => f.val (t + -A.offset u a), by
    have := code_shift f.property (-A.offset u a)
    rw [Arm.offset, ← Arm.d, mul_neg, mul_div_cancel₀ _ h.d_ne, add_neg_cancel] at this
    exact this⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨fun t => g.val (t+A.offset u a), by
    have := code_shift g.property (A.offset u a)
    rw [Arm.offset, mul_div_cancel₀ _ h.d_ne, zero_add] at this
    exact this⟩
  left_inv f := Subtype.ext (funext fun _ => congrArg f.val (by simp))
  right_inv g := Subtype.ext (funext fun _ => congrArg g.val (by simp))

/-- Transverse interpolation. -/
def sweep (h : Good A) (u a) (L : A.center) : A.curve u a →ₗ[K0] P → K0 :=
  interpolate A.e 0 (A.height u a) ∘ₗ
    A.W.subtype ∘ₗ L.val ∘ₗ (h.shift u a).toLinearMap

lemma sweep_apply (h : Good A) (u a L f) :
    h.sweep u a L f =
      interpolate A.e 0 (A.height u a) (L.val (h.shift u a f)).val := rfl

lemma sweep_mem [InfiniteLaws] (h : Good A) (u a L f) :
    h.sweep u a L f ∈ unary (1/A.e) :=
  interpolate_mem h.e_pos (L.val (h.shift u a f)).property _

/-- Convert curve sections to frame samples. -/
def sample (h : Good A) {u a} (f : A.curve u a) (y : Plane) : A.Sample :=
  (phase (A.height u a) (vp A.r ⬝ᵥ y) • h.shift u a f, A.height (u+y) a)

lemma sample_point (h : Good A) {u a} (f : A.curve u a) (y) (t) :
    A.point (t+A.offset (u+y) a) (h.sample f y).2 =
      along A.p a t + unpull A.B (u+y) :=
  h.point_offset ..

variable [PhaseLaws]

lemma test_sample (h : Good A) {u a} (f : A.curve u a) (y L) :
    test (h.sample f y) L = h.sweep u a L f (-(vp A.r ⬝ᵥ y)) := by
  change (L.val _).val _ = _
  simp only [sample, map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
  rw [sweep_apply, interpolate_apply, zero_div, add_zero, phase_neg_right, div_inv_eq_mul,
    mul_comm, A.height_add]

lemma sample_eval (h : Good A) {u a} (f : A.curve u a) (y) (t) :
    (h.sample f y).1.val (t+A.offset (u+y) a) =
      pairing (along A.p a t + unpull A.B u) y *
        interpolate A.d (twist A.B u A.p a) t f.val (vp A.p ⬝ᵥ y) := by
  change phase (A.height u a) _ * f.val (_ + -A.offset u a) = _
  rw [A.offset_add, ← h.point_offset u a t, Arm.point, along, pairing_add_left,
    pairing_smul_vp_left, pairing_smul_vp_left, interpolate_apply, ← Arm.offset]
  rw [add_comm (A.offset u a), ← add_assoc, add_neg_cancel_right,
    mul_assoc, mul_div_cancel₀ _ (phase_ne _ _)]

end Good

variable [PhaseLaws]

omit [Division] [TorsionData] [UnaryLaws] in
lemma Good.transport {A : Arm} (h : Good A) (x z u y : Plane) :
    tr A (x + unpull A.B (u+y)) (z + unpull A.B (u+y)) *
      pairing (x + unpull A.B u) y *
      pairing (z + unpull A.B u) (-y) = deck A.B u (z-x) x := by
  rw [tr, add_sub_add_right_eq_sub, deck, deck, add_zero, mulVec_add, mp_unpull h.neg.ne,
    ← add_assoc, pairing_add_right, pairing_sub_left z x y, pairing_neg_right, pairing_add_left,
    pairing_add_left]
  field_simp [pairing_ne]

namespace Pair

variable {A D : Arm}

omit [Phases] [PhaseLaws] [Division] [TorsionData] [UnaryLaws] in
lemma unpull_right (h : Pair A D) (u) :
    unpull D.B (-u) = unpull A.B u := by
  rw [← unpull_mp h.right.neg.ne (unpull A.B u), h.opp, mp_neg, neg_mulVec,
    mp_unpull h.left.neg.ne]

lemma sample_kernel (h : Pair A D)
    {u a b} (f : A.curve u a) (g : D.curve (-u) b)
    {ι : Type} [Fintype ι] {t s : ι → P} (hc : Crossings A.p D.p a b t s) (y) :
    h.kernel (h.left.sample f y) (h.right.sample g (-y)) =
      ∑ i, deck A.B u (along D.p b (s i) - along A.p a (t i)) (along A.p a (t i)) *
        interpolate A.d (twist A.B u A.p a) (t i) f.val (vp A.p ⬝ᵥ y) *
        interpolate D.d (twist D.B (-u) D.p b) (s i) g.val (-(vp D.p ⬝ᵥ y)) := by
  have he : unpull D.B (-u + -y) = unpull A.B (u+y) := by
    rw [← neg_add, h.unpull_right]
  have hc' : Intersects A D (h.left.sample f y).2 (h.right.sample g (-y)).2
      (fun i => t i + A.offset (u+y) a) (fun i => s i + D.offset (-u + -y) b) :=
    translate_cross hc Periods.zero (by
      intro t s
      rw [← Arm.point, ← Arm.point, h.right.sample_point, h.left.sample_point, he,
        add_sub_add_right_eq_sub, add_zero])
  rw [h.formula _ _ hc']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tie, h.right.sample_point, h.left.sample_point, h.left.sample_eval,
    h.right.sample_eval, he, h.unpull_right, dotProduct_neg,
    ← h.left.transport _ _ _ y]
  ring

end Pair
end Corridor
end OAI.NumberTheory.Langlands.ED.Code
