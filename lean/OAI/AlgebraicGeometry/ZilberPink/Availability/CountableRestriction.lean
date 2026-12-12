module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.RestrictedData
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Growth
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.External

/-! Trim countably many coordinates. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Nonstandard PeriodBounds HodgeBounds

namespace Trim

section

variable [M : World]
variable {I : Ix}

abbrev Book (I : Ix) := ★(Leaf I.α)
abbrev margin (L : Book I) := ☆L.δ

variable [Nonstandard.Arith M]

def Cheap (L : Book I) (r : ★ℝ) (z : ★ℂ) : Prop :=
  ☆(IsAlgebraic ℚ z) ∧ ∀ m : ℕ, ☆(Arith.height z) ≤ r * (margin L / 2^m)

abbrev Thin (L T : Book I) : Prop :=
  ☆(Inside L T) ∧ margin L / 2 ≤ margin T

end

theorem trim_all : ∀ᵂ M, ∀ {I : Ix} (L : Book I) (r : ★ℝ) (_ : 0 < r)
    (K : Type) [Countable K] [Nonempty K] (f : K → ★ℂ) (_ : ∀ z, Cheap L r (f z)),
    ∃ T : Book I, Thin L T ∧ ∀ z, ☆(Kept T ⬡(f z) r) := by
  eventually M =>
  intro I L r hr K _ _ f c
  let x := margin L
  have xp : 0 < x := by transfer +zeta; exact L.pos
  have small (s : Finset K) : ∃ T : Book I, ☆(Inside L T) ∧
      (∃ m : ℕ, x / 2 + x / 2^m ≤ margin T) ∧
      ∀ z ∈ s, ☆(Kept T ⬡(f z) r) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨L, by transfer; exact Inside.refl _, ⟨1,?_⟩, by simp⟩
      rw [pow_one,add_halves]
    | @insert z s _ ih =>
      obtain ⟨S,i,⟨m,h⟩,e⟩ := ih
      let d := x / 2 + x / 2^(m+1)
      have hd : 0 < d := by unfold d; positivity
      have g : x / 2^(m+1) ≤ margin S - d := by
        dsimp [d]
        rw [pow_succ, ← div_div]
        linarith
      have t := ((c z).2 (m+1)).trans (mul_le_mul_of_nonneg_left g hr.le)

      obtain ⟨T,j,p,n⟩ : ∃ T : Book I, ☆(Inside S T) ∧ ☆(Kept T ⬡(f z) r) ∧ margin T = d := by
        transfer [hr, hd, (c z).1, t]
        exact refine_once S hr hd ‹_› t
      refine ⟨T,by transfer [i,j]; exact i.trans j,⟨m+1,n.ge⟩,?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact p
      transfer [j,e w hw]
      exact Kept.of_inside ‹_› j
  have : ∃ T : Book I, ∀ z, Thin L T ∧ ☆(Kept T ⬡(f z) r) := by
    saturate
    intro s
    obtain ⟨T,i,⟨m,h⟩,e⟩ := small s
    exact ⟨T,fun z k => ⟨⟨i,le_trans (le_add_of_nonneg_right (by positivity)) h⟩,e z k⟩⟩
  obtain ⟨T,h⟩ := this
  exact ⟨T,(h (Classical.ofNonempty)).1,fun z => (h z).2⟩

end Trim
end OAI.AlgebraicGeometry.ZilberPink.Availability
