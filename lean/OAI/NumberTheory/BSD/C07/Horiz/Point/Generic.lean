module

public import OAI.NumberTheory.BSD.C07.Horiz.Wall
import OAI.NumberTheory.BSD.C07.Horiz.Action
import OAI.NumberTheory.BSD.C07.Horiz.WallRow

/-!
# Generic unary shortening laws
-/

public section

open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.Horiz

variable [UnaryAPI] [TorsAPI]

section

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo) {z : Axis}
    (hz : z.div = true) {a b c : ℚ}

omit [UnaryAPI] in
private theorem ok_tors_sq (z : Axis) (h : a ≤ b) (g : Dyad) :
    OK E ((b-a) • z.sq) (tors E z.color z.row g (b-a))
      (((b-a : ℚ) : ℝ) • logSlack (z.color.geo E)) :=
  ok_tors E z.agRow g.isOfFinAddOrder (sub_nonneg.mpr h)

include hz

theorem Zshorten_integral (h : a ≤ b) (g : Dyad) :
    (Z C a).Integral
      (C.tw (((b-a : ℚ) : ℝ) • logSlack (z.color.geo E)) (Z C b))
      (Zshorten C E z a b g) :=
  Zmul_integral C hz (ok_tors_sq E z h g)

variable [PlainAPI] [OKAPI]

omit [TorsAPI] in
theorem Zshorten_self (a : ℚ) (g : Dyad) :
    Zshorten C E z a a g = (Z C a).fiber.id := by
  rw [Zshorten, sub_self, tors_zero, Zmul_one _ _ hz]

theorem Zshorten_comp (h : a ≤ b) (h' : b ≤ c) (g : Dyad) :
    Zshorten C E z b c g ∘ₒ Zshorten C E z a b g = Zshorten C E z a c g := by
  unfold Zshorten
  rw [Zmul_comp C hz (ok_tors_sq E z h g) (ok_tors_sq E z h' g)]
  symm
  refine Zmul_congr C hz (ok_tors_sq E z (h.trans h') g) ?_
  rw [← sub_add_sub_cancel c b a, mul_comm]
  exact tors_add E _ _ g.isOfFinAddOrder (sub_nonneg.mpr h') (sub_nonneg.mpr h)

variable {E}

theorem Zmul_Zshorten {a' b' : ℚ} (h : a ≤ a') (e : b' - a' = b - a)
    {f d} (hf : OK E ((b - a) • z.sq) f d) (g : Dyad) :
    Zmul C E z a' b' f ∘ₒ Zshorten C E z a a' g =
      Zshorten C E z b b' g ∘ₒ Zmul C E z a b f := by
  have e' : b' - b = a' - a := by linarith
  have h' : b ≤ b' := by rw [← sub_nonneg, e', sub_nonneg]; exact h
  unfold Zshorten
  rw [Zmul_comp C hz (ok_tors_sq E z h g) (e.symm ▸ hf),
    Zmul_comp C hz hf (ok_tors_sq E z h' g), e', mul_comm]

theorem Zop_Zshorten {a' b' : ℚ} (h : a ≤ a') (e : b' - a' = b - a)
    {s} (hs : s ∈ marks E ((b - a) • z.sq)) (g : Dyad) :
    (Zop C E z a' b' s).fiber ∘ₒ Zshorten C E z a a' g =
      Zshorten C E z b b' g ∘ₒ (Zop C E z a b s).fiber := by
  rw [Zop_fiber C hz (e.symm ▸ hs), Zop_fiber C hz hs]
  exact Zmul_Zshorten C hz h e ((valid_sq hz _).ok_pluck hs) g

variable (E)

theorem Zshorten_sq {a' b' : ℚ} (h : a ≤ a') (e : b' - a' = b - a)
    (h' : a ≤ b) (g g' : Dyad) :
    Zshorten C E z a' b' g' ∘ₒ Zshorten C E z a a' g =
      Zshorten C E z b b' g ∘ₒ Zshorten C E z a b g' := by
  rw [Zshorten, e]
  exact Zmul_Zshorten C hz h e (ok_tors_sq E z h' g') g

end

end OAI.NumberTheory.BSD.Horiz
