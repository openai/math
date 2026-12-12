module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.RegularSamples
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.IndexSet

/-! Standard width of the Hodge flags. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
open Nonstandard

abbrev margin [M : World] {n : Ix} (x : Sm n) : ★ ℕ := ☆(x.B.L)

lemma margin_borne [Tangent.Current] :
    ∀ᵂ M, ∀ {S : Scale} {n : Ix} {f : Fl n} {x : S.PhaseSection n},
      S.Rooted f → S.SeedSection f x →
      ∀ v, Standard (margin (x v)) := by
  eventually M =>
  rintro S n f x rf ⟨a, _, h⟩ v
  obtain ⟨d, sd, rd⟩ := rf.ready
  apply sd.of_le
  specialize h v
  transfer [h, rd]
  obtain ⟨_, rfl⟩ := h
  exact rd.width

lemma margin_powered [Tangent.Current] :
    ∀ᵂ M, ∀ {S : Scale} {n : Ix} {x : S.PhaseSection n},
      S.Powered x → ∀ v, Standard (margin (x v)) := by
  eventually M =>
  intro S n x h v
  induction h with
  | unit => apply standard_zero.of_le; transfer; exact le_rfl
  | atom r x y =>
    have h := ‡margin_borne r x v
    have i := ‡margin_borne r y v
    apply (h.add i).of_le; transfer; exact le_rfl
  | sum _ _ h i => apply (h.max i).of_le; transfer; exact le_rfl
  | tensor _ _ h i => apply (h.add i).of_le; transfer; exact le_rfl
  | dual _ h => apply h.of_le; transfer; exact le_rfl

end OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
