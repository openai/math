module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Loft
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Hands
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Weak

/-! A finite chord pattern using the two coordinate exposures and their sum.
The triple-pair argument forces both diagonal coefficients to vanish on
comparing the poles. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Spindle Var
open scoped Ac

variable {M : ModeAlg} {w : Tree}

def Grip.cover (b : Grip M w) : Set (Set (Ticket M w)) :=
  {{b.x,b.y}, {b.x,b.z}, {b.y,b.z}}

namespace Currency.Legal

variable {f : Ticket M w → ℝ} (h : Legal f) (b : Grip M w)
include h

theorem shot_neg (r s : ℝ) :
    f (b.shot (-r) (-s)) = f (b.shot r s) := by
  rw [h.shot,h.shot b r]
  ring

theorem shot_chord (N : ∀ t, 0 ≤ f t) {r s x y : ℝ}
    (hz : f (b.shot r s) = 0 ∨ f (b.shot x y) = 0) :
    f (b.shot (r+x) (s+y)) = f (b.shot (r-x) (s-y)) := by
  rcases hz with hz|hz
  · rw [← h.shot_neg b (r-x)]
    exact h.slide N (slide_rods b.xs 2 (by ring) (by ring)) hz
  · exact h.slide N (slide_rods b.xs 2 (by ring) (by ring)) hz

theorem via_cover (hw : b.Wide) (N : ∀ t, 0 ≤ f t)
    (H : ∀ r s x y, {b.shot r s, b.shot x y} ∈ b.cover →
      f (b.shot (r+x) (s+y)) = f (b.shot (r-x) (s-y))) (t) :
    f t = 0 := by
  apply h.dies N (p := b.p) hw.axes
  change f b.total = 0
  have e₁ := H 1 0 0 1 (.inl rfl)
  have e₂ := H 1 0 1 1 (.inr (.inl rfl))
  have e₃ := H 0 1 1 1 (.inr (.inr rfl))
  conv at e₁ =>
    lhs; rw [h.shot]
  conv at e₂ =>
    lhs; rw [h.shot]
  conv at e₃ =>
    lhs; rw [h.shot]
  conv at e₁ =>
    rhs; rw [h.shot]
  conv at e₂ =>
    rhs; rw [h.shot]
  conv at e₃ =>
    rhs; rw [h.shot]
  rw [h.total]
  linear_combination e₂ / 4 + e₃ / 4 - e₁ / 2

end Currency.Legal

namespace Atelier

variable {G : Ac.{0}} [Abel G] {S : Atelier G (Ticket M w)}
    {Z : G} {z : S.M Z} (h : S.Stock z)

include h

theorem Stock.legal {X} (x : S.M X) (U) :
    Currency.Legal (fun j => S.d j x U) := h.currency ..

theorem Stock.clears {b : Grip M w} (hw : b.Wide) :
    S.Clears b.cover := by
  intro X Y x y f hweak
  have k : Currency.Legal (fun j => S.pole j x y f) :=
    (h.legal x ⊤).sub (h.legal _ _)
  refine (S.pole_eq_zero ..).mp (k.via_cover b hw (fun _ => S.pole_nonneg ..) ?_ S.tr)
  intro r s u v hc
  apply (hweak _ hc).diagonal
  intro j hj _ x y U n hj'
  apply ((h.legal y U).sub (h.legal x U)).shot_chord b (fun _ => sub_nonneg.mpr (n _))
  have e := sub_eq_zero.mpr (hj'.antisymm (n _))
  rcases hj with hx|hx
  · subst j; exact Or.inl e
  · rw [Set.mem_singleton_iff] at hx
    subst j; exact Or.inr e

end Atelier
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
