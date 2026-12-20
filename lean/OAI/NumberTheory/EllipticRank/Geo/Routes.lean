module

public import OAI.NumberTheory.EllipticRank.Geo.Yards

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

namespace Layer

variable (j : Layer p)

/-- Can cable hub to stage at one node. -/
theorem descend (x : Node p) : (j.attic (· = x)).Sends (j.hall x) 1 := by
  have eq : 1 + (j.attic (· = x)).jump (j.hall x) = x.s.P := by
    rw [Bobbin.ratio]
    exact mul_div_cancel_left₀ _ (by rises : j.Q ≠ 0)
  refine ⟨by cash only [eq,x.s.P_rule], by cash only [eq,x.s.P_rule],?_,?_⟩
  · change |x.s.paint 1 - j.paint 1| = 1; simp
  rw [eq]
  change Close _ ((Nat.card (j.roof (· = x)) : ℝ) * _) (Nat.card (j.ground x))
  rw [roof_card,shareCount_eq,ground_card,mul_assoc]
  have c := (x.s.shares_close.mul_right (by rises : 0 ≤ x.s.P^8))
  rw [div_mul_cancel₀ _ (by rises)] at c
  exact (c.widen (by rises)).mul_left (Nat.cast_nonneg _)

/-- ... then to next hub if not top. -/
theorem ascend (h : j.Open) (x : Node p) : (j.hall x).Sends ((j.next h).attic (· = x)) 1 := by
  have eq : 1 + (j.hall x).jump ((j.next h).attic (· = x)) = 4/x.s.P := by
    rw [Bobbin.ratio]
    change (j.next h).Q / x.s.level j = _
    rw [j.next_Q, Shape.level]
    field_simp [show j.Q ≠ 0 by rises]
  refine ⟨by cash only [eq,x.s.P_rule], by cash only [eq,x.s.P_rule],?_,?_⟩
  · change |(j.next h).paint 1 - x.s.paint 1| = 1; simp
  rw [eq]
  change Close _ ((Nat.card (j.ground x) : ℝ) * _) (Nat.card ((j.next h).roof (· = x)))
  rw [roof_card,shareCount_eq,ground_card,next_echo,div_pow]
  rw [show j.echo * (p.copies : ℝ) * (4^8 / x.s.P^8) = ((4:ℝ)^8*j.echo) * (p.copies / x.s.P^8) by
    show j.echo * (p.copies : ℝ) * (4^8 / x.s.P^8) = _
    ring]
  exact (x.s.shares_close.symm.widen (by rises)).mul_left (by positivity)

/-- Can cable directly hub at Z to next hub at X when shares match sufficiently. -/
theorem forward (h : j.Open) (X Z : Mask p)
    (bal : Close (p.e.s^10) (shareCount X) (shareCount Z)) :
    (j.attic Z).Sends ((j.next h).attic X) Hue.red.tag := by
  have eq : 1 + (j.attic Z).jump ((j.next h).attic X) = 4 := by
    rw [Bobbin.ratio]
    change (j.next h).Q / j.Q = _
    rw [j.next_Q,mul_div_cancel_right₀ _ (by rises)]
  refine ⟨by linarith only [eq], by linarith only [eq],j.paint_next h,?_⟩
  rw [eq]
  change Close _ ((Nat.card (j.roof Z) : ℝ) * _) (Nat.card ((j.next h).roof X))
  rw [roof_card,roof_card,next_echo,mul_comm _ ((4:ℝ)^8),←mul_assoc]
  exact bal.symm.mul_left (by positivity)

end Layer

end OAI.NumberTheory.EllipticRank.Geo
