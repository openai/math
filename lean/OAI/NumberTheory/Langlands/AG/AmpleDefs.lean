module

public import OAI.NumberTheory.Langlands.AG.QC.Sec.Nonvanishing
public import OAI.NumberTheory.Langlands.AG.QC.Pow
public import OAI.NumberTheory.Langlands.AG.SchemeDefs

/-!
# Ampleness

Definition via a covering by affine nonvanishing opens. Includes that the space
is a quasi-compact scheme. Relative definition by every affine base change.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y : Space k}

/-- An ample line. Includes that `X` is a quasi-compact scheme. -/
structure Ample (L : QC.Line X) : Prop where
  isScheme : IsScheme X
  compact : CompactSpace X.Pt
  cover (p : X.Pt) :
    ∃ (n : ℤ) (s : (L.pow n).sheaf.Sec), 0 < n ∧ p ∈ s.nonvanishing ∧ IsAffine s.away.space

/-- A relatively ample line. -/
def RelAmple (f : X ⟶ Y) (L : QC.Line X) : Prop :=
  ∀ ⦃X' Y' : Space k⦄ ⦃g : X' ⟶ X⦄ ⦃f' : X' ⟶ Y'⦄ ⦃g' : Y' ⟶ Y⦄,
    IsPullback g f' f g' → IsAffine Y' → Ample (L.pull g)

variable {f : X ⟶ Y} {L : QC.Line X}

lemma RelAmple.base {X' Y' : Space k} {g : X' ⟶ X} {f' : X' ⟶ Y'} {g' : Y' ⟶ Y}
    (h : RelAmple f L) (s : IsPullback g f' f g') : RelAmple f' (L.pull g) :=
  fun _ _ _ _ _ t ↦ h (t.paste_horiz s)

lemma RelAmple.ample (h : RelAmple f L) (hy : IsAffine Y) : Ample L :=
  h (show IsPullback (𝟙 X) f f (𝟙 Y) from .of_horiz_isIso ⟨by simp⟩) hy

end OAI.NumberTheory.Langlands.AG
