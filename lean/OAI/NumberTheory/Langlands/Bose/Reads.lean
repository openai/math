module

public import OAI.NumberTheory.Langlands.Bose.Test
public import OAI.NumberTheory.Langlands.Bose.MaskSheet
public import OAI.NumberTheory.Langlands.PLBasic

/-!
# Semantic exposure reads

This is the compositional criterion; it does not mention any concrete
decomposition of the observable or product. It will let us compare
arbitrary constructions in a fixed background via PL arithmetic.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor _root_.MeasureTheory
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

/-- Probe `x` permits observable `y` to be read to profile `g`. -/
structure Reads (p : Price Space K) (b : ℝ) (s : Back Space K A)
    (x : Sheet Space A) (y : A) (g : Space → ℝ) : Prop where
  pl : IsPL g
  pays : ∀ (m : Mask Space), m.Valid → m.profile 0 < g 0 →
    Pays p s x (m.sheet b y)
      (∫ z, max (m.profile z) (g z) - g z ∂(beta b))

variable {p : Price Space K} {b : ℝ} {s : Back Space K A} {x : Sheet Space A}
  {y : A} {g : Space → ℝ}

theorem Reads.free (r : Reads p b s x y g)
    (m : Mask Space) (hm : m.Valid) (h0 : m.profile 0 < g 0)
    (h : m.profile ≤ g) : Free p s x (m.sheet b y) := by
  simpa only [max_eq_right (h _), sub_self, integral_zero, pays_zero] using r.pays m hm h0

theorem Reads.right (r : Reads p b s x y g) (z : Sheet Space A) :
    Reads p b s (x * z) y g := by
  refine ⟨r.pl, fun m hm h0 w => ?_⟩
  rw [mul_right_comm x z, mul_assoc, mul_assoc x z]
  exact r.pays m hm h0 _

theorem Reads.left (r : Reads p b s x y g) (z : Sheet Space A) :
    Reads p b s (z * x) y g := by
  rw [mul_comm]
  exact r.right z

theorem Free.reads {z : Sheet Space A} (h : Free p s x z)
    (r : Reads p b s (x * z) y g) (hz : Under p s 1 z) : Reads p b s x y g := by
  refine ⟨r.pl, fun m hm h0 w => ?_⟩
  have a : Under p s x (x*z) := by simpa only [mul_one] using hz.mul_left x
  exact (a.mul_right _ w).trans ((r.pays m hm h0 w).trans (by gcongr; exact h w))

end OAI.NumberTheory.Langlands.Bose
