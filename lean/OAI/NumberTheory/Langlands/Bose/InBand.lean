module

public import OAI.NumberTheory.Langlands.Bose.Body
public import OAI.NumberTheory.Langlands.PLBasic

/-! # Total exposure upgrade supported in a temperature band -/

public section
namespace OAI.NumberTheory.Langlands.Bose

open Analysis.Langlands.Square

/-- The difference between total profile and body is nonnegative,
and vanishes outside the open square-radius band. -/
structure InBand (a b : ℝ) (B : Body) (f : ℂ → ℝ) : Prop where
  pos : 0 < a
  pl : IsPL f
  le : ∀ z, B z ≤ f z
  mem : ∀ z, B z < f z → a < D z ∧ D z < b

theorem Body.isPL (B : Body) : IsPL B := by
  have h (c : ℂ) : IsPL (fun z : ℂ => inner ℝ z c) := by
    refine (IsPL.linear (innerₗ ℂ c)).congr ?_
    intro z
    exact real_inner_comm z c
  exact (IsPL.sup' B.nonempty (fun c _ => h c)).congr fun z => (B.apply_eq z).symm

namespace InBand

variable {a b : ℝ} {B : Body} {f : ℂ → ℝ}

theorem at_zero (h : InBand a b B f) : f 0 = 0 := by
  rcases (h.le 0).eq_or_lt with e | s
  · rw [← e, B.at_zero]
  · have := (h.mem _ s).1
    rw [D_zero] at this
    exact (lt_asymm h.pos this).elim

theorem refl (ha : 0 < a) (b : ℝ) (B : Body) : InBand a b B B :=
  ⟨ha, B.isPL, fun _ => le_rfl, fun _ h => (lt_irrefl _ h).elim⟩

end InBand
end OAI.NumberTheory.Langlands.Bose
