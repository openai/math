module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Arcs

/-!
# The recovery horizon

For a palette level F and span bound L, any compatible family
of regular values on arcs shorter than L has a common wire representative
on all arcs of span < δ.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars Raw P2 P4 _root_.CategoryTheory CategoryTheory Limits SharedCat FM

variable {C : Context}

def Tone (C : Context) (F : Level) (L : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ h : δ ≤ L,
    ∀ {B : Block C} {S} {D : Sheet C} {M : FAb}
      {i j : B.J} {see : Sees (.glob S) F} {γ : F.G}
      {le : L ≤ Node.reach S}, i ≠ j →
      ∀ z : Ray D M i j see γ le,
        ∃ y : Thread D M, ∀ {w} (s : Span δ w), tap _ y = z.val (s.mono h)

lemma Tone.pos {F : Level} {L : ℝ} (h : Tone C F L) : 0 < L :=
  let ⟨_,p,e,_⟩ := h
  p.trans_le e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
