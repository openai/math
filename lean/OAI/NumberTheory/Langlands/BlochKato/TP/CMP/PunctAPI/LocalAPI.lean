module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album.Library.Punctual
public import OAI.NumberTheory.Langlands.BlochKato.TP.Illustrated
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Ready
public import OAI.NumberTheory.Langlands.MotionProjection
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt

/-!
# Punctuality interface for Compact

This module specifies the PUNCT input-output relation. The
inputs are stage hypotheses, a compatible album passing the book
hypotheses, and geometric ambient and general lemmas. The only
output needed is punctuality, for every prime coefficient.
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio

class PunctAPI : Prop where
  punctual
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
      [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
      [StabProjection K] {S : Stage K} {B : Album S.nominal}
    (A : Affix S.F B) (L : B.Library) :
    S.Ready → A.Illustrated → S.nominal.Scale → L.Book →
    (∃ r : Rates K, r.Valid) → Pixel.ReceiptAPI K → ∀ ℓ : ℕ, ℓ.Prime → L.Punctual ℓ

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
